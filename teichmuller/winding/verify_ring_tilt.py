"""Generate and certify strictly stable mirror words for tilt lambda = -1/8.

Python 3.11+, standard library and the adjacent ring verification modules.
    python -B verify_ring_tilt.py
    python -B verify_ring_tilt.py --size 1027 --emit
    python -B verify_ring_tilt.py --size 33 --bits 00000101

The optional bit string lists the h independent pairs in order: 1 means
s_j=+1 and 0 means -1. A supplied word is verified without descent.
Only the initial guess uses floating point. Descent signs, full stability,
extremal sites and printed numerical enclosures use directed arithmetic.
The checks certify finite examples, not global optimality or a limit law.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import accumulate
from math import acos, cos, exp, floor, pi

from verify_gap import exp_bounds
from verify_ring import UNIT, chord
from verify_ring_next_center import Mirror, signs
from verify_winding import Interval, LOG2, PI, log_bounds, require, show


TILT = Q(-1, 8)
SIZES = (33, 35, 65, 67, 129, 131, 257, 259, 513, 515,
         1025, 1027, 2049, 2051)


def cube_root(k):
    """Enclose k^(1/3) by integer bisection."""
    scale = 10**22
    target = k*scale**3
    lo, hi = 0, 1 << ((target.bit_length()+2)//3)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3 <= target:
            lo = mid
        else:
            hi = mid
    require(lo**3 <= target < hi**3, "root bounds")
    return Interval(Q(lo, scale), Q(hi, scale))


def edge_location():
    """Enclose x0 = acos(exp(lambda))/pi, via 2 cos(pi*x) as a chord."""
    target = 2*exp_bounds(TILT)
    lo, hi = Q(0), Q(1, 2)
    for _ in range(62):
        mid = (lo+hi)/2
        s = Q(1, 2)-mid
        value = chord(s.denominator, s.numerator)
        if value.lo > target.hi:
            lo = mid
        elif value.hi < target.lo:
            hi = mid
        else:
            raise ArithmeticError("unresolved cosine comparison")
    return Interval(lo, hi)


def initial(mirror):
    # Numerical seed only. The certificate does not assume its accuracy.
    bits = [0]
    total, last = 0.0, 0
    for j in range(1, mirror.h+1):
        x = (2*j+mirror.b-0.5)/mirror.k
        total += acos(min(1.0, cos(pi*x)/exp(float(TILT))))/pi
        current = floor(total+0.5)
        bits.append(2*(current-last)-1)
        last = current
    return bits


def tilted_moves(mirror, bits, field):
    """Yield (k*UNIT/4) times the tilted energy changes, on the integer grid."""
    scale = mirror.k*UNIT*TILT
    require(scale.denominator == 1, "tilt is exact in fixed point")
    scale = scale.numerator
    for value, p, q, direction in mirror.proposals(bits, field):
        # V changes by -2*direction on I. The linear term is
        # -2*lambda*sum(V_i-V_0), so the centered size is |I|-k*1_{0 in I}.
        size = 4*(q-p+1)
        if p == 0:
            size += 2*mirror.b-1-mirror.k
        if q == mirror.h:
            size -= 2
        yield value+scale*direction*size, p, q, direction


def descend(mirror):
    bits = initial(mirror)
    word = signs(mirror.k, bits)
    field = mirror.field(word)
    steps = 0
    while True:
        value, p, q, _ = min(tilted_moves(mirror, bits, field))
        require(abs(value) > mirror.margin, ("unresolved move", mirror.k, p, q))
        if value > 0:
            break
        bits = mirror.move(bits, p, q)
        new = signs(mirror.k, bits)
        for j, (u, v) in enumerate(zip(word, new)):
            if u != v:
                factor = mirror.k*(v-u)
                field = [x+factor*mirror.g[i-j] for i, x in enumerate(field)]
        word = new
        steps += 1
    require(field == mirror.field(word), "integer potential drift")
    return bits, field, steps


def audit_stability(mirror, bits, field):
    """Independent centered-prefix calculation of every flip and exchange.

    Flip j adds 2*s_j on A_j=[-l_j,l_j], l_j=2j+b-1. An exchange of
    opposite signs is exactly the sum of two such changes. Compute cross
    terms from the second-difference kernel, not the proposal formulas.
    """
    k, h, b, g = mirror.k, mirror.h, mirror.b, mirror.g
    kernel = [g[i-1]+g[(i+1) % k]-2*g[i] for i in range(k)]
    sums = list(accumulate(kernel*3, initial=0))
    radius = [0]+[2*j+b-1 for j in range(1, h+1)]
    word = signs(k, bits)
    single = [0]
    for j, l in enumerate(radius[1:], 1):
        length = 2*l+1
        # Check the sign and both physical ends directly by a cyclic Laplacian.
        shift = [2*bits[j]*int(min(i, k-i) <= l) for i in range(k)]
        moved = bits.copy()
        moved[j] *= -1
        require([s+shift[i-1]+shift[(i+1) % k]-2*shift[i]
                 for i, s in enumerate(word)] == signs(k, moved), ("flip", j))
        energy = length*kernel[0]+2*sum((length-i)*kernel[i]
                                        for i in range(1, length))
        total = sum(field[i] for i in range(-l, l+1))
        correction = k*UNIT*TILT*(length-k)
        require(correction.denominator == 1, "nonintegral tilt")
        single.append(k*energy+bits[j]*(total-correction.numerator))

    stream = tilted_moves(mirror, bits, field)
    flips = exchanges = 0
    least_exchange = None
    for p in range(h+1):
        if p:
            # cross[l] = <1_{[-l,l]}, D 1_{A_p}>. Use evenness and
            # cyclic running sums, in O(k) time and space for this p.
            l = radius[p]
            cross = [sums[k+l+1]-sums[k-l]]
            for i in range(1, k//2+1):
                cross.append(cross[-1]+2*(sums[k+i+l+1]-sums[k+i-l]))
            require(cross[-1] == 0, "zero kernel mass")
        for q in range(p, h+1):
            if p == 0 and q == h:
                continue
            if p == 0:
                direct = single[q+1]
                flips += 1
            elif q == h:
                # Same physical flip as the complementary prefix.
                direct = single[p]
            elif bits[p] == bits[q+1]:
                continue
            else:
                direct = single[p]+single[q+1]-2*k*cross[radius[q+1]]
                least_exchange = (direct if least_exchange is None else
                                  min(least_exchange, direct))
                exchanges += 1
            value, first, last, _ = next(stream)
            require((first, last, value) == (p, q, direct),
                    ("independent move mismatch", k, p, q))
            # Per-entry error <=3 for g, <=12 for the kernel and <=3k(k+1)
            # for the field. On ANY set I the scaled change error is
            # <=12 k^3+3k^2(k+1)<32 k^3. The linear term is rationally exact.
            require(direct > mirror.margin, ("not strictly stable", k, p, q))
    require(next(stream, None) is None and flips == h and
            exchanges == bits.count(1)*bits.count(-1), "incomplete move audit")

    def delta(value):
        # Report the full change, not the quarter-energy used in proposals.
        return Interval(Q(4*(value-mirror.margin), k*UNIT),
                        Q(4*(value+mirror.margin), k*UNIT))

    return exchanges, delta(min(single[1:])), (
        delta(least_exchange) if least_exchange is not None else None)


def certify(mirror, bits, field, steps, edge, emit):
    k = mirror.k
    require(len(bits) == mirror.h+1 and bits[0] == 0 and
            set(bits[1:]) <= {-1, 1}, "binary pair vector")
    require(sum(field) == 0 and field[1:] == field[:0:-1], "centered mirror")
    count, flip, exchange = audit_stability(mirror, bits, field)
    error = 3*k*(k+1)

    def extremum(direction):
        # Exact reflection reduces the list to one half. Certify a unique
        # maximizer there rather than choosing among coincident intervals.
        values = [direction*x for x in field[:k//2+1]]
        site = values.index(max(values))
        require(all(j == site or y+2*error < values[site]
                    for j, y in enumerate(values)), ("unresolved extremal site", k))
        return site, Interval(Q(field[site]-error, k*UNIT),
                              Q(field[site]+error, k*UNIT))

    low_site, low = extremum(-1)
    high_site, high = extremum(1)
    gain = mirror.log_gain(field)
    root = cube_root(k)
    scaled = root*root*gain
    # Check also via the two independently enclosed extremal values.
    check = 4*LOG2-log_bounds(k)-Q(mirror.g[0], UNIT)-(high-low)/2
    check = check.widen(Q(3, UNIT))
    require(check.lo <= gain.hi and gain.lo <= check.hi, "gain mismatch")
    require(gain.lo > 0, "R must strictly exceed 1/16 in this example")
    a = log_bounds(16/PI.hi).lo
    require(low.lo > TILT-a and high.hi < TILT+a, "centered tilt budget")
    first = bits.index(1)
    center = Q(4*first+2*mirror.b-1, 2)
    offset = (Interval(center, center)-k*edge)/root
    print(f"k={k} b={mirror.b} steps={steps} flips={mirror.h} exchanges={count}")
    print(f"  min delta(flip)={show(flip, 10)}"
          f"  min delta(swap)={show(exchange, 10) if exchange else 'none'}")
    print(f"  min U at +/-{low_site}: {show(low, 10)}"
          f"  max U at +/-{high_site}: {show(high, 10)}")
    print(f"  first positive j={first} c_j={center}"
          f"  (c_j-k*x0)/k^(1/3)={show(offset, 9)}")
    print(f"  k^(2/3) log(16R)={show(scaled, 9)}")
    if emit:
        print("  bits:", "".join("1" if x == 1 else "0" for x in bits[1:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, help="one odd k >= 33")
    parser.add_argument("--bits", help="recheck given pair bits; requires --size")
    parser.add_argument("--emit", action="store_true", help="print independent pair bits")
    args = parser.parse_args()
    if args.size is not None and (args.size < 33 or not args.size % 2):
        parser.error("size must be odd and at least 33")
    if args.bits is not None and (args.size is None or len(args.bits) != args.size//4
                                  or not set(args.bits) <= {"0", "1"}):
        parser.error("supply --size and exactly floor(size/4) binary digits")
    edge = edge_location()
    print("lambda = -1/8; x0 = acos(exp(lambda))/pi in", show(edge, 16))
    for k in SIZES if args.size is None else (args.size,):
        mirror = Mirror(k)
        if args.bits is None:
            bits, field, steps = descend(mirror)
        else:
            bits = [0]+[2*int(bit)-1 for bit in args.bits]
            field = mirror.field(signs(k, bits))
            steps = "replay"
        certify(mirror, bits, field, steps, edge, args.emit)
    print("PASS: strict single-flip and opposite-pair stability, not global optimality.")


if __name__ == "__main__":
    main()
