"""Integer checks for ring-abstract.md.  Run from winding/ with python -B.

There are no numerical cutoffs for a limiting assertion in this script.
Examples only: one nonlinear system, one folded linear system, a finite
flat-kernel optimum, and the local edit for flat and triangular averages.
"""
from fractions import Fraction
from itertools import combinations, product
from verify_ring_abstract_height import radial_scan


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def osc(values):
    return max(values)-min(values)


def group_scores(y):
    """Two nonlinear, directed channels, unrelated symmetric quartic energy."""
    n = len(y)
    readings = [[0]*n for _ in range(2)]
    energy = 0
    for i, yi in enumerate(y):
        for r in range(1, n):
            d = yi-y[(i+r) % n]
            readings[0][i] += (r+2)*d**3
            readings[1][i] += (n+1-r)*(d**3+3*d)
            energy += (1+min(r, n-r))*d**4
        readings[0][i] += 11
        readings[1][i] -= 5
    return osc(readings[0]+readings[1]), energy


def group_check():
    count = 0
    for k in range(2, 7):
        for step in range(k):
            base = [i*step % k for i in range(k)]
            opt_o, opt_e = group_scores(base)
            for lifts in product((-1, 0, 1), repeat=k):
                y = [v+k*a for v, a in zip(base, lifts)]
                test_o, test_e = group_scores(y)
                good = osc(y) < k
                require((test_o == opt_o) == (test_e == opt_e) == good, y)
                require(test_o >= opt_o and test_e >= opt_e, y)
                high = max(y)
                after = [v-k*(v == high) for v in y]
                require((group_scores(after)[1] >= test_e) == good, y)
                count += 1
    print("PASS: nonlinear channels and highest plateaux:", count)


def linear_scores(y, weights):
    k = len(y)
    force = [sum(w*(v-y[(i+r) % k]) for r, w in enumerate(weights))
             for i, v in enumerate(y)]
    return osc(force), sum(a*b for a, b in zip(y, force))


def single_site_trap():
    y = [0, 1, 2, 1]*2  # heights scaled by two
    w = [0, 1, 1, 1, 8, 1, 1, 1]
    before = linear_scores(y, w)
    for i in range(8):
        for step in (-2, 2):
            other = y.copy()
            other[i] += step
            require(linear_scores(other, w)[1] >= before[1]+24, other)
    after = linear_scores([v-2*(v == 2) for v in y], w)
    require((before[0], after[0], before[1]-after[1]) == (16, 8, 16), "trap")
    print("PASS: eight-site single-coordinate trap")


def primitive(rhs):
    """Cyclic second primitive by two sums; rhs has already been scaled."""
    k = len(rhs)
    slope = [0]
    for value in rhs:
        slope.append(slope[-1]+value)
    require(slope[-1] == 0 and sum(slope) % k == 0, "nonintegral slope")
    offset = sum(slope)//k
    v = [0]
    for t in slope[1:]:
        v.append(v[-1]+t-offset)
    require(v.pop() == 0, "nonperiodic height")
    return v


def paired_check():
    count = 0
    for n in range(2, 12):
        w = [0]+[1+(min(l, 2*n-l)**2 % 7) for l in range(1, 2*n)]
        for m in range(n+1):
            mechanical = {tuple(((j+1)*m+h)//n-(j*m+h)//n for j in range(n))
                          for h in range(n)}
            scores = {}
            for ones in combinations(range(n), m):
                d = tuple(int(j in ones) for j in range(n))
                rhs = [z*2*n for bit in d for z in (2*bit-1, 1-2*bit)]
                v = primitive(rhs)
                scores[d] = linear_scores(v, w)
                count += 1
            for column in (0, 1):
                best = min(row[column] for row in scores.values())
                winners = {d for d, row in scores.items() if row[column] == best}
                require(winners == mechanical, (n, m, column))
    print("PASS: labelled paired words:", count)


LEFT = (1, 0, 1, 0, 0, 1, 1, 0)
RIGHT = (0, 1, 1, 1, 0, 0, 0, 1)
EDIT = (0, 1, 1, 1, 0, -1, -1, 0)


def bits(y, unit):
    """Recover bits from second differences, checking every site."""
    k = len(y)
    require(unit % k == 0, "height scale")
    c = (unit//k)*(k//2)
    result = bytearray()
    for i, v in enumerate(y):
        b = c-(y[i-1]+y[(i+1) % k]-2*v)
        require(b in (0, unit), (i, b))
        result.append(b//unit)
    require(sum(result) == k//2, "number of ones")
    return result


def apply_edit(y, unit, start, direction):
    k = len(y)
    before = bits(y, unit)
    after = before[:]
    other = y.copy()
    for j, dz in enumerate(EDIT):
        i = (start+j) % k
        require(before[i] == (LEFT[j] if direction == 1 else 1-LEFT[j]), i)
        after[i] = RIGHT[j] if direction == 1 else 1-RIGHT[j]
        other[i] += direction*unit*dz
    require(bits(other, unit) == after, "unexpected changed bit")
    return other


def flat_scores(y, unit):
    k = len(y)
    variance = k*sum(t*t for t in y)-sum(y)**2
    return Fraction(2*osc(y), unit), Fraction(4*variance, (k*unit)**2)


def flat_winner():
    k = 5001
    y = radial_scan(k)   # The exact algorithm from ring-abstract-height.md
    rhs = [k//2-k*bit for bit in bits(y, k)]
    require([t-y[0] for t in y] == primitive(rhs), "reconstruction")
    before, e = flat_scores(y, k)
    other = apply_edit(y, k, 2361, -1)
    after, f = flat_scores(other, k)
    change = k*(e-f)
    require((before, after, change) ==
            (Fraction(4032, 1667), Fraction(4304, 1667), Fraction(3112, 15003)),
            "finite optimum")
    print(f"PASS: k={k}, exact flat winner {before} -> {after}, "
          f"k times energy drop {change}")


def centered(k):
    """Centered construction, via the bits rather than an explicit primitive."""
    m = k//2
    b = m % 2
    counts = [(4*j*(j-b)-(m+b-2*j)+2*k)//(4*k) for j in range(m+1)]
    n = bytearray([0])
    for last, now in zip(counts, counts[1:]):
        n.extend((1-now+last, now-last))
    y = primitive([m-k*bit for bit in n])
    require(bits(y, k) == n, "centered word")
    return y


def convolution(y, triangular):
    """Return (unit*kernelsum*Z, kernelsum), for integer unit*Y as input.

    The triangular kernel is w(x)=3/2-2 dist(x,Z). Weights are scaled by
    2k. Delta^2 of the scaled weight consists of three atoms on the odd ring.
    """
    k = len(y)
    if not triangular:
        mean_numerator = sum(y)
        return [k*t-mean_numerator for t in y], k
    m = k//2
    norm = 2*k*k+1

    def direct(j):
        return sum((3*k-4*abs(r))*y[(j+r) % k] for r in range(-m, m+1))

    first, second = direct(0), direct(1)
    previous, current = first, second
    result = [norm*y[0]-first]
    for j in range(1, k+1):
        delta = 4*(y[(j-m) % k]+y[(j+m) % k]-2*y[j % k])
        if j < k:
            result.append(norm*y[j]-current)
        previous, current = current, 2*current-previous+delta
    require((previous, current) == (first, second), "triangular periodicity")
    require(result[m] == norm*y[m]-direct(m), "direct convolution at midpoint")
    require(sum(result) == 0, "convolution mean")
    return result, norm


def in_box(y, z, norm):
    k = len(y)
    mid = min(z)+max(z)
    direction = -1 if mid > 0 else 1
    for i, v in enumerate(y):
        a = (direction*(y[(i+1) % k]-v)) % k
        if 2400*k <= 10000*a <= 2405*k:
            denominator = 2*k*norm
            u = (direction*(2*z[i]-mid)+(a+k)*norm) % denominator
            if 9*denominator <= 1000*u <= 10*denominator:
                yield i, direction


def smooth_window(k, triangular):
    y = centered(k)
    z, norm = convolution(y, triangular)
    before = Fraction(2*osc(z), k*norm)
    require(before <= Fraction(251, 100), "hypothesis on oscillation")
    selected = list(in_box(y, z, norm))
    require(selected, "no example in the selected phase box")
    for i, direction in selected:
        other = apply_edit(y, k, i-3, direction)
        new_z, new_norm = convolution(other, triangular)
        require(new_norm == norm, "changed normalization")
        after = Fraction(2*osc(new_z), k*norm)
        energy_diff = sum(v*a-t*b for v, a, t, b in zip(y, z, other, new_z))
        change = Fraction(4*energy_diff, k*k*norm)
        require(change >= Fraction(1, 5) and after > Fraction(255, 100), i)
        label = "triangular" if triangular else "flat"
        print(f"PASS: k={k}, {label}, i={i}, sign={direction}, "
              f"osc {before} -> {after}, k times energy drop {change}")


def main():
    group_check()
    single_site_trap()
    paired_check()
    flat_winner()
    for triangular in (False, True):
        smooth_window(500001, triangular)


if __name__ == "__main__":
    main()
