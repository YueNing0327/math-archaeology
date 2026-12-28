"""Exact combinatorics, switching costs and bridge checks for free.md.

Run: python -B kempe/curve-rank/free.py
A bit is 1 iff the indicated conjugate pair has the color of the root -1.
All costs use ordinary monomials, not a normalized symmetric-power basis.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt


def product(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


@lru_cache(None)
def factors(indices, constant):
    result = [constant, 1]
    for j in indices:
        result = product(result, [4*j, 0, 1])
    return result


def scaled(c, a):
    return [c*x for x in a]


def polynomial_sum(*terms):
    return [sum(a[j] for a in terms if j < len(a)) for j in range(max(map(len, terms)))]


def residue(a, h):
    """Remainder modulo t^2+h, in the basis 1,t."""
    return [sum(x*(-h)**j for j, x in enumerate(a[k::2])) for k in range(2)]


def quotient(dividend, divisor):
    """Exact polynomial division over the integers."""
    work = dividend[:]
    answer = [0]*(len(work)-len(divisor)+1)
    for i in reversed(range(len(answer))):
        q, r = divmod(work[i+len(divisor)-1], divisor[-1])
        assert r == 0
        answer[i] = q
        for j, value in enumerate(divisor):
            work[i+j] -= q*value
    assert not any(work)
    return answer


def coprime(a, b):
    """Euclidean algorithm over Q; remove integer content to control bit growth."""
    a, b = a[:], b[:]
    while b:
        while a and len(a) >= len(b):
            gap = len(a)-len(b)
            a = polynomial_sum(scaled(b[-1], a), [0]*gap + scaled(-a[-1], b))
            while a and not a[-1]:
                a.pop()
            if a:
                content = gcd(*a)
                a = [x//content for x in a]
        a, b = b, a
    return len(a) == 1


def verify_bridge(A, B, i):
    """Construct the bridge center over Q(sqrt(m)); check its Jacobian exactly.

    F, G, S, R here are twice those at lambda=2 in the unscaled formulas:
    z(F+G)R + S^2 + FG = 0 at the collision. Keep constant and radical
    parts separate even when m happens to be a square.
    """
    d, h = len(A)+1, 4*i+2
    F, G = scaled(4, A), scaled(-1, B)
    M = polynomial_sum(F, G)
    pencil = product([h, 0, 1], M)
    assert len(pencil) == d+1 and pencil[-1] != 0
    FG = product(F, G)
    constant, linear = residue(scaled(-1, FG), h)
    assert constant and not linear
    # sqrt(-FG) mod z = r(t) sqrt(m)/T. No complex arithmetic is needed.
    if constant > 0:
        r, m, T = [1], constant, 1
    else:
        r, m, T = [0, 1], -h*constant, h
    p, q = residue(M, h)
    conjugate = [p, -q]
    denominator = T*(p*p + h*q*q)
    assert denominator > 0
    # beta = (u + v sqrt(m))/denominator,  S = (s0 + s1 sqrt(m))/denominator.
    u = residue(product(scaled(-T, F), conjugate), h)
    v = residue(product(r, conjugate), h)
    s0 = polynomial_sum(scaled(denominator, F), product(u, M))
    s1 = product(v, M)
    real = polynomial_sum(product(s0, s0), scaled(m, product(s1, s1)),
                          scaled(denominator**2, FG))
    radical = scaled(2, product(s0, s1))
    # R is minus these quotients divided by denominator^2.
    for term in (real, radical):
        assert len(quotient(term, pencil)) <= d-1
    assert len(s0) <= d and len(s1) <= d
    # Coprimality with S times its conjugate proves that the linear map
    # (dR, dS) -> pencil*dR + 2S*dS, of size 2d-1, is nonsingular.
    norm = polynomial_sum(product(s0, s0), scaled(-m, product(s1, s1)))
    assert coprime(norm, pencil)


def verify_centers(count):
    """All exterior colorings at all events, not just minimizing paths."""
    checked = 0
    for i in range(1, 2*count):
        exterior = [j for j in range(1, 2*count+1) if j not in (i, i+1)]
        for reds in combinations(exterior, count-1):
            A = factors(reds, 1)
            B = factors(tuple(j for j in exterior if j not in reds), -1)
            verify_bridge(A, B, i)
            checked += 1
    return checked


def parity_square(A, B):
    """A=(t+1)a(t^2), B=(t-1)b(t^2): test the two-variable norm formula."""
    a, b = A[1::2], B[1::2]
    assert a == A[::2] and scaled(-1, b) == B[::2]
    sa, sb = [0]+a, [0]+b
    a, b = a+[0], b+[0]
    return 8*sum((x*y - u*v)**2 for x, u in zip(sa, a) for y, v in zip(b, sb))


def swap(colors, i):
    """1-based i; the two slots in the tuple have offsets i-1 and i."""
    return colors[:i-1] + (colors[i], colors[i-1]) + colors[i+1:]


def enumerate_routes(start):
    """At each event skip or make its sole nontrivial cheap transposition."""
    states = {start: {0: 1}}
    for i in range(1, len(start)):
        reached = {}
        for colors, histogram in states.items():
            for target in {colors, swap(colors, i)}:
                updated = reached.setdefault(target, {})
                for count, ways in histogram.items():
                    steps = count + (target != colors)
                    updated[steps] = updated.get(steps, 0) + ways
        states = reached
    return states.get(start[1:]+start[:1], {})


def exterior_factors(colors, i):
    assert colors[i-1] != colors[i]
    def indices(bit):
        return tuple(j for j, x in enumerate(colors, 1) if x == bit and j not in (i, i+1))
    return factors(indices(1), 1), factors(indices(0), -1)


def twice_chord_matrix(A, B):
    """The integer matrix 2D. The constant in z cancels from its definition."""
    t2A, t2B = [0, 0]+A, [0, 0]+B
    A, B = A+[0, 0], B+[0, 0]
    size = len(A)
    matrix = [[t2A[i]*B[j] + t2A[j]*B[i] - A[i]*t2B[j] - A[j]*t2B[i]
               for j in range(size)] for i in range(size)]
    for k in range(2*size-1):
        assert sum(row[k-i] for i, row in enumerate(matrix) if 0 <= k-i < size) == 0
    return matrix


def path_cost(start):
    """Return the event indices and radicands for C = sum sqrt(4 ||D||^2)."""
    colors = start
    events, radicands = [], []
    for i in range(1, len(start)):
        after = swap(colors, i)
        if after != colors:
            A, B = exterior_factors(colors, i)
            matrix = twice_chord_matrix(A, B)
            square = sum(entry**2 for row in matrix for entry in row)
            assert square == parity_square(A, B) > 0
            events.append(i)
            radicands.append(square)
        colors = after
    assert colors == start[1:]+start[:1]
    assert len(events) == len(start)//2
    return tuple(events), tuple(radicands)


SCALE = 10**12


def interval(squares):
    """Integer multiples of 1/SCALE; upper endpoint is strict."""
    lower = sum(isqrt(q*SCALE*SCALE) for q in squares)
    return lower, lower+len(squares)


def decimal(scaled):
    return f"{scaled//SCALE}.{scaled%SCALE:012d}"


def verify_exchange(records):
    """Test every adjacent-event and color-exchange estimate before minimizing."""
    c = Fraction(1, 4)
    for colors, ((lo, _), events, squares) in records.items():
        costs = dict(zip(events, squares))
        assert records[tuple(1-x for x in colors)][2] == squares
        for i, k in zip(events, events[1:]):
            ratio = (i+c)*(i+1+c)/((k+c)*(k+1+c))
            assert costs[k] <= ratio**2*costs[i]
        i = events[0]
        for j in range(i+1, len(colors)):
            if colors[j] == colors[i]:
                continue
            other = list(colors)
            other[i], other[j] = other[j], other[i]
            (_, hi), indices, changed = records[tuple(other)]
            assert hi <= lo
            assert set(indices) == (set(events)-{i}) | {j}
            R = (i+c)*(i+1+c)/((j+c)*(j+1+c))
            L = (i+c)*(j+1-c)/((i-c)*(j+1+c))
            assert 1-R > (L-1)*(i+c)
            for k, square in zip(indices, changed):
                if k == j:
                    assert square <= R**2 * costs[i]
                else:
                    assert square <= L**2 * costs[k]


def verify(count):
    records = {}
    for selected in combinations(range(2*count), count):
        colors = tuple(int(j in selected) for j in range(2*count))
        assert enumerate_routes(colors) == {count: 1}
        events, squares = path_cost(colors)
        records[colors] = (interval(squares), events, squares)
    verify_exchange(records)
    best = min(records, key=records.get)
    (lo, hi), events, squares = records[best]
    winners = []
    for start, ((lower, upper), _, radicands) in records.items():
        if lower < hi:
            assert sorted(radicands) == sorted(squares)
            winners.append(''.join(map(str, start)))
    assert set(winners) == {"1"*count+"0"*count, "0"*count+"1"*count}
    assert events == tuple(range(count, 2*count))
    print(f"N={count}, {len(records)} starts. Optimal: {winners}, events: {events}")
    print(f"  C = sum sqrt(q) for q={squares}")
    print(f"  {decimal(lo)} <= C < {decimal(hi)}")


if __name__ == "__main__":
    for number in (1, 2, 3, 4, 5, 6):
        verify(number)
        print(f"  {verify_centers(number)} bridge centers and linearizations verified")
