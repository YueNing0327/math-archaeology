"""Two bar-and-pin realizations of theta + 2 phi (stdlib, no files written).

python -B kempe/bar_check.py
python -B kempe/bar_check.py --snapshot A --path 11 --degrees 360 --half -1

Abbott, Generalizations of Kempe's Universality Theorem, pp. 34-38:
https://web.mit.edu/tabbott/www/papers/mthesis.pdf#page=34
Ideal planar model: pins O and E fixed, crossings and coincidences allowed.
Checks a constructed lift, not uniqueness, manufacturability or dynamics.
"""

import argparse
import cmath
import json
from itertools import product
from math import radians, sqrt


def ray(degrees):
    return cmath.exp(1j * radians(degrees))


class Frame:
    """Complex coordinates plus a simple graph of prescribed lengths."""

    def __init__(self, theta, phi, signs):
        self.points = {"O": 0j, "E": 1+0j, "theta": ray(theta), "phi": ray(phi)}
        self.bars = {}
        self.signs = iter(signs)
        self.join_error = 0.0
        for name in ("E", "theta", "phi"):
            self.bar("O", name, 1)

    def vertex(self, name, position):
        # Repeated ports must coincide; never overwrite their earlier positions.
        previous = self.points.setdefault(name, position)
        self.join_error = max(self.join_error, abs(previous-position))
        return previous

    def bar(self, start, end, length):
        edge = tuple(sorted((start, end)))
        if start == end or self.bars.setdefault(edge, length) != length:
            raise ValueError(f"inconsistent edge: {edge}")

    def brace(self, name, b, c, d, long, short, first_mid, last_mid):
        """Quad O-B-C-D; type K,M on long sides and L,N on short sides."""
        mids = (first_mid, name+".L", name+".M", last_mid)
        for u, v, mid, length in zip(("O", b, c, d), (b, c, d, "O"), mids,
                                     (long, short, long, short)):
            self.bar(u, v, length)
            self.vertex(mid, (self.points[u] + self.points[v])/2)
            self.bar(u, mid, length/2)
            self.bar(mid, v, length/2)
        # The OUTER pair L,N stays distinct even if K=M. Its directed
        # normal gives one continuous choice of the brace on the whole loop.
        inner_radius = 2*long
        outer_squared = inner_radius**2 + (long**2-short**2)/4
        left, right = self.points[mids[1]], self.points[mids[3]]
        span = right-left
        height = sqrt(outer_squared - abs(span)**2/4)
        normal = 1j*span/abs(span)
        apex = name+".apex"
        self.vertex(apex, (left+right)/2 + next(self.signs)*height*normal)
        for index, mid in enumerate(mids):
            self.bar(mid, apex, sqrt(outer_squared) if index % 2 else inner_radius)

    def reflect(self, gate, source, axis, target):
        """Propagate using the geometry, not the desired output angle."""
        x_name, z_name = "double."+source, "half."+target
        x = self.vertex(x_name, 2*self.points[source])
        y = self.points[axis]
        # Exchange X,Y by reflecting across their perpendicular bisector.
        # P is the image of O. In the degenerate triangle YWP, YW:YP = 1:4.
        p_name, w_name = gate+".P", gate+".W"
        p = self.vertex(p_name, 3/(x-y).conjugate())
        w = self.vertex(w_name, y+(p-y)/4)
        self.bar(p_name, w_name, 1.5)
        # Exchange O,W by another reflection, recovering Z from Y.
        z = self.vertex(z_name, y + w*(1 - 2*(y*w.conjugate()).real/abs(w)**2))
        self.vertex(target, 2*z)
        self.vertex(w_name, 0.75/(y-z).conjugate())
        self.bar("O", target, 1)
        self.bar(z_name, target, 0.5)
        self.brace(gate+".outer", x_name, p_name, axis, 2, 1, source, "half."+axis)
        self.brace(gate+".inner", axis, w_name, z_name, 1, 0.5,
                   "half."+axis, "quarter."+target)

    def bar_error(self):
        return max(abs(abs(self.points[u]-self.points[v])-length)
                   for (u, v), length in self.bars.items())

    def export(self):
        return {"pins": ["O", "E"], "inputs": ["theta", "phi"], "output": "out",
                "vertices": {k: [v.real, v.imag] for k, v in self.points.items()},
                "bars": [[u, v, length] for (u, v), length in sorted(self.bars.items())]}


def pose(route, theta, phi, signs, half=1, previous=None):
    frame = Frame(theta, phi, signs)
    if route == "A":
        frame.reflect("G1", "E", "phi", "twice_phi")
        root = cmath.sqrt(frame.points["theta"]*frame.points["twice_phi"])
        if previous is None:
            midpoint = half*root
        else:
            midpoint = min((root, -root), key=lambda z: abs(z-previous.points["m"]))
        frame.vertex("m", midpoint)
        frame.reflect("G2", "theta", "m", "twice_phi")
        frame.reflect("G3", "E", "m", "out")
    elif route == "B":
        frame.reflect("G1", "theta", "E", "negative_theta")
        frame.reflect("G2", "negative_theta", "phi", "out")
    else:
        raise ValueError("unknown route")
    return frame


def distance(first, second):
    if first.points.keys() != second.points.keys() or first.bars != second.bars:
        raise ValueError("the linkage changed during motion")
    return max(abs(point-second.points[name]) for name, point in first.points.items())


def verify():
    for route, count in (("A", 6), ("B", 4)):
        halves = (1, -1) if route == "A" else (1,)
        errors = dict(bar=0., join=0., output=0., return_pose=0.)
        samples = 0
        largest_step = 0.
        changed = {}

        def check(frame, theta, phi):
            nonlocal samples
            samples += 1
            errors["bar"] = max(errors["bar"], frame.bar_error())
            errors["join"] = max(errors["join"], frame.join_error)
            errors["output"] = max(errors["output"], abs(frame.points["out"]-ray(theta+2*phi)))

        # Check all independent brace choices in a generic pose and a flat one.
        for signs, half, (theta, phi) in product(product((1, -1), repeat=count),
                                                halves, ((-30, 75), (0, 0))):
            check(pose(route, theta, phi, signs, half), theta, phi)
        for path, (a, b), sign, half in product(("11", "10", "01"), ((-30, 75), (0, 0)),
                                               (1, -1), halves):
            signs = (sign,)*count
            previous = None
            for step in range(721):
                theta, phi = a+int(path[0])*step, b+int(path[1])*step
                frame = pose(route, theta, phi, signs, half, previous)
                check(frame, theta, phi)
                if step == 0:
                    start = frame
                else:
                    largest_step = max(largest_step, distance(frame, previous))
                if step in (360, 720):
                    flip = route == "A" and step == 360 and path[0] == "1"
                    expected = pose(route, a, b, signs, -half if flip else half)
                    errors["return_pose"] = max(errors["return_pose"], distance(frame, expected))
                    if flip and abs(abs(frame.points["m"]-start.points["m"])-2) > 1e-10:
                        raise AssertionError("missing half turn")
                    if not flip and distance(frame, start) > 1e-10:
                        raise AssertionError("unclosed lift")
                    if step == 360 and (a, b, sign, half) == (-30, 75, 1, 1):
                        changed[path] = sum(abs(z-start.points[k]) > 1e-10
                                            for k, z in frame.points.items())
                previous = frame
        if max(errors.values()) > 1e-10:
            raise AssertionError(errors)
        print(f"{route}: {len(frame.points)} vertices, {len(frame.bars)} bars, {samples} poses;",
              " ".join(f"max_{key}={value:.3g}" for key, value in errors.items()))
        print(f"  default vertices displaced after one turn: {changed}; "
              f"two turns: none; max 1-degree step: {largest_step:.4g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", choices=("A", "B"), help="print one linkage as JSON")
    parser.add_argument("--path", choices=("11", "10", "01"), default="11")
    parser.add_argument("--degrees", type=int, default=0, help="integer from 0 to 720")
    parser.add_argument("--half", type=int, choices=(1, -1), default=1)
    args = parser.parse_args()
    if args.snapshot:
        if not 0 <= args.degrees <= 720:
            parser.error("degrees must be between 0 and 720")
        current = None
        for t in range(args.degrees+1):
            current = pose(args.snapshot, -30+int(args.path[0])*t, 75+int(args.path[1])*t,
                           (1,)*6, args.half, current)
        print(json.dumps(current.export(), indent=2))
    else:
        verify()
