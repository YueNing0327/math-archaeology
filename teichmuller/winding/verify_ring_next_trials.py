"""Exact integer moves and directed bounds for ring-next-trials.md.

Python 3.11+, standard library. Run python -B verify_ring_next_trials.py.
Uses the adjacent verify_ring.py, verify_gap.py and verify_winding.py.
Searches for a stable word, never claims global optimality.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import groupby, product

from verify_gap import exp_bounds
from verify_ring import costs, UNIT
from verify_winding import Interval, LOG2, PI, log_bounds, require, show


def constants():
    require(PI.hi/33 < Q(1, 10), "angular range")
    require((3-Q(4, 100))**2 > 8 and (4-Q(4**3, 600))**2 > 14,
            "z3 and z4")
    require(Q(15, 14)*(Q(1, 8)+Q(1, 14)) < Q(1, 4) and
            Q(14, 15)*Q(9, 16) == Q(21, 40) and
            Q(15, 14)*PI.hi**2/4 < 3, "kernel estimates")
    require(4*(1-Q(1, 200))*(3-Q(4, 100)) > 11 and 11**3 > 2**10,
            "seam exclusion")
    require(Q(1, 4)-Q(3, 48**2) > Q(1, 5) and
            40*50**2 == 10**5, "gap estimates")


def sequence(bits):
    """Left-half d, with an unused leading zero -> symmetric signs."""
    return [1]+[s for d in bits[1:]+[1-x for x in bits[:0:-1]]
                for s in (2*d-1, 1-2*d)]


def quadratic(k, centered):
    m = k//2
    old = 0
    values = [1]
    for j in range(1, m+1):
        new = (4*j*j+2*k-centered*(m-2*j))//(4*k)
        s = 2*(new-old)-1
        values.extend((s, -s))
        old = new
    return values


class Trial:
    def __init__(self, k):
        require(k >= 33 and k % 4 == 1, "k=4h+1 >=33")
        self.k = k
        self.h = k//4
        weights, _, _ = costs(k)
        self.g = [-w for w in weights]
        self.g[0] = self.g[1]-int(UNIT*LOG2.lo)
        # Every g in units of UNIT has absolute error <=3.
        require(UNIT*(LOG2.hi-LOG2.lo) < 1, "log 2 precision")
        self.margin = 20*k**3

    def field(self, signs):
        """Compute k*UNIT times the centered potential with integer kernels."""
        k = self.k
        require(len(signs) == k and sum(signs) == 1 and set(signs) == {-1, 1},
                "balanced signs")
        # g*sigma = sum(g) - 2*sum(g shifted to negative sites).
        off = (k-1)*sum(self.g)
        shifts = [i for i, s in enumerate(signs) if s < 0]
        return [off-2*k*sum(self.g[j-i] for i in shifts) for j in range(k)]

    def log_gain(self, field):
        # log(16 R). Error in k*UNIT*U_i is at most 3k(k+1).
        k = self.k
        osc = Q(max(field)-min(field), 2*k*UNIT)
        value = 4*LOG2-log_bounds(k)-Q(self.g[0], UNIT)-osc
        return value.widen(Q(3*(k+2), UNIT))

    def changes(self, d, field, long_moves):
        """One quarter of the energy change, multiplied by k*UNIT.

        For a consecutive block of length n, the indicator energy is
        2*(g[n]-g[0]). For two disjoint reflected blocks telescope their
        cross term as well. All quantities use the SAME integer kernel.
        """
        k, h, g = self.k, self.h, self.g
        prefix = [0]
        for j in range(h+1):
            prefix.append(prefix[-1]+2*(field[2*j]+field[2*j+1]))
        for b in range(h+1):
            for e in range(b, h+1 if long_moves else b+1):
                if b == 0 and e == h:
                    continue
                if b == 0 and long_moves:
                    # Prefix [0,e] and suffix [e+1,h] make the same flip.
                    continue
                if b and e < h and d[b] == d[e+1]:
                    continue
                sign = 2*d[b]-1 if b else 1-2*d[e+1]
                total = prefix[e+1]-prefix[b]
                if b == 0:
                    total -= field[0]
                    energy = 2*(g[4*e+3]-g[0])
                elif e == h:
                    total -= 2*field[2*h]
                    energy = 2*(g[4*b-1]-g[0])
                else:
                    energy = 4*(g[2*(e-b+1)]-g[0])
                    energy += 2*(g[4*b-1]+g[4*e+3]-2*g[2*b+2*e+1])
                yield k*energy-sign*total, b, e, sign

    def audit_moves(self):
        """Independently sum every legal interval on every left word at 33."""
        k, h = self.k, self.h
        g = self.g
        kernel = [g[i-1]+g[(i+1) % k]-2*g[i] for i in range(k)]
        tested = 0
        for word in product((0, 1), repeat=h):
            bits = [0, *word]
            signs = sequence(bits)
            u = self.field(signs)
            for j in range(1, h+1):
                for i in (2*j-2, 2*j-1):
                    require((2*bits[j]-1)*(u[i+2]-u[i]) > self.margin, "two chains")
            moves = list(self.changes(bits, u, True))
            require(len(moves) == h+word.count(0)*word.count(1), "move count")
            for value, b, e, sign in moves:
                sites = set(range(2*b, 2*e+2))
                sites.update({(-i) % k for i in sites})
                quadratic_term = sum(kernel[i-j] for i in sites for j in sites)
                require(value == k*quadratic_term-sign*sum(u[i] for i in sites),
                        ("energy identity", word, b, e))
                changed = bits.copy()
                if b:
                    changed[b] -= sign
                if e < h:
                    changed[e+1] += sign
                v = [-2*sign*int(i in sites) for i in range(k)]
                require(sequence(changed) ==
                        [s+v[i-1]+v[(i+1) % k]-2*v[i] for i, s in enumerate(signs)],
                        "second difference")
                tested += 1
        print(f"PASS: all {tested} legal changes for 256 symmetric inputs at k=33.")

    def descend(self, long_moves):
        k, h = self.k, self.h
        # A shifted square is just a starting point, not a stability claim.
        starts = [(4*j+1)**2//(16*k) for j in range(h+1)]
        bits = [0]+[b-a for a, b in zip(starts, starts[1:])]
        signs = sequence(bits)
        u = self.field(signs)
        steps = 0
        while True:
            value, b, e, sign = min(self.changes(bits, u, long_moves))
            # Each entry of the integer second-difference kernel has error
            # <=12, and each field error <=3k(k+1). Thus the total error
            # on a change in these units is less than 20*k^3.
            require(abs(value) > self.margin, ("unresolved change", k, b, e))
            if value > 0:
                break
            if b:
                bits[b] -= sign
            if e < h:
                bits[e+1] += sign
            updated = sequence(bits)
            for j, (before, after) in enumerate(zip(signs, updated)):
                if before != after:
                    factor = k*(after-before)
                    u = [x+factor*self.g[i-j] for i, x in enumerate(u)]
            signs = updated
            steps += 1
        require(u == self.field(signs), "recomputed centered potential")
        longest = max(sum(1 for _ in entries) for _, entries in groupby(bits[1:]))
        gain = self.log_gain(u)
        require(gain.lo > 11*PI.hi**2/(12*k*k)+Q(1, 10**5*(longest+2)**2),
                "finite lower bound")
        references = [self.log_gain(self.field(quadratic(k, z))) for z in (0, 1)]
        gap = gain-max(references, key=lambda val: val.hi)
        scaled = Interval((exp_bounds(gain.lo).lo-1)*k/16,
                          (exp_bounds(gain.hi).hi-1)*k/16)
        name = "interval" if long_moves else "local"
        print(f"{k} {name} moves={steps} G={longest} "
              f"k*(R-1/16)={show(scaled, 9)} log gain vs references={show(gap, 9)}")
        return gap


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, help="one size k=4h+1 >=33")
    parser.add_argument("--interval", action="store_true", help="allow long moves")
    args = parser.parse_args()
    constants()
    if args.size is not None:
        Trial(args.size).descend(args.interval)
        return
    Trial(33).audit_moves()
    for k in (33, 65, 129, 257, 513, 1025, 2049):
        gap = Trial(k).descend(k <= 257)
        require(gap.lo > Q(1, 100*k*k), ("comparison to both references", k))
    print("PASS: directed energy decrease, stability, and two quadratic comparisons.")


if __name__ == "__main__":
    main()
