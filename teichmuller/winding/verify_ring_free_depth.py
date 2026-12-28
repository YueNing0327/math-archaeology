"""Independent exact checks for ring-free-depth.md. Standard library, Python 3.10+.

Use increasing MZV indices, 0 (10)^a 100 (10)^b 100 (10)^c 1.
Rows are scaled by 4^r to make the normalized Zagier cuts integral.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb
from collections import defaultdict
from itertools import product, combinations


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


@cache
def edge(m, power):
    """4^m [x^power y^(2m-power)] p_m(x,y)."""
    if 0 <= power <= 2*m:
        return (4**m - power % 2) * comb(2*m, power)
    return 0


def bracket(m, n, i, j, k):
    """Three-edge alternating bracket, for i+j+k=2(m+n)."""
    return ((edge(m, j) - edge(m, i)) * edge(n, k)
            + (edge(m, k) - edge(m, j)) * edge(n, i)
            + (edge(m, i) - edge(m, k)) * edge(n, j))


@cache
def zagier(a, b):
    """Single-3 projection; direct binomial formula, not from edge()."""
    m = a+b+1
    return 4**m*comb(2*m, 2*a+2) - (4**m-1)*comb(2*m, 2*b+1)


def two_cuts(m, a, b, c):
    """Brown's four types of cuts on a double-3 word, before antisymmetry."""
    total = 0
    left = a+b+1-m
    if left >= 0:
        partial = 4**m*((b >= m)-(a >= m))
        for i in range(max(0, m-1-b), min(m, a+1)):
            j = m-1-i
            partial += zagier(i, j)-zagier(j, i)
        total += partial*zagier(left, c)
    right = b+c+1-m
    if right >= 0:
        partial = 4**m*((c >= m)-(b >= m))
        for i in range(max(0, m-1-c), min(m, b+1)):
            j = m-1-i
            partial += zagier(i, j)
            if j < c:
                partial -= zagier(j, i)
        total += partial*zagier(a, right)
    return total


def triples(total):
    for a in range(total+1):
        for b in range(total-a+1):
            yield a, b, total-a-b


def nullspace(rows, size):
    """Exact row echelon form, returning a rational basis of the kernel."""
    pivots = {}
    for row in rows:
        work = list(map(Fraction, row))
        for i in range(size):
            if not work[i]:
                continue
            if i not in pivots:
                pivots[i] = [value/work[i] for value in work]
                if len(pivots) == size:
                    return []
                break
            factor = work[i]
            for j in range(i, size):
                work[j] -= factor*pivots[i][j]
    result = []
    for i in range(size):
        if i in pivots:
            continue
        vector = [0]*size
        vector[i] = 1
        for p in sorted(pivots, reverse=True):
            vector[p] = -sum(pivots[p][q]*vector[q] for q in range(p+1, size))
        result.append(vector)
    return result


def depth_two(m, n, t):
    """Evaluate the unscaled depth-2 polynomial at (t,0,1)."""
    return (t**(2*m)*((t-1)**(2*n)-1) + t**(2*n)-(t-1)**(2*n)
            + (t-1)**(2*m)*(1-t**(2*n)))


def falling(start, count):
    out = 1
    for i in range(count):
        out *= start-i
    return out


def verify_wave(m, n, r):
    """Check y^0 of Q on the odd-even-odd component including boundary."""
    for a in range(r-2):
        i, j = 2*a+1, 2*(r-3-a)+1
        value = 0
        for s, t, u in triples(2):
            factors = (falling(i+2*s, 2*s) * falling(2*t, 2*t)
                       * falling(j+2*u, 2*u))
            value += ((1 if 2 in (s, t, u) else -2) * factors
                      * bracket(m, n, i+2*s, 2*t, j+2*u))
        require(value == 0, ('wave equation', r, m, n, a, value))


def check(r):
    pairs = [(m, r-m) for m in range(1, (r+1)//2)]
    size = len(pairs)
    # A degree-2r homogeneous depth-2 polynomial is determined by these values.
    relations = nullspace(([depth_two(m, n, t) for m, n in pairs]
                           for t in range(2*r+1)), size)
    # A column for each bracket, one coordinate per double-3 Hoffman word.
    coordinates = {}
    for a, b, c in triples(r-2):
        row = []
        for m, n in pairs:
            direct = two_cuts(m, a, b, c)-two_cuts(n, a, b, c)
            indirect = (bracket(m, n, 2*a+1, 2*b+2, 2*c+1)
                        - bracket(m, n, 2*a+2, 2*b+2, 2*c))
            require(direct == indirect, ('cut', m, n, a, b, c, direct, indirect))
            row.append(direct)
        coordinates[a, b, c] = row
    for m, n in pairs:
        verify_wave(m, n, r)
    if not relations:
        return r, size, 0, 0

    def restricted(row):
        return [sum(a*b for a, b in zip(row, vec)) for vec in relations]

    for i, j, k in triples(r):
        row = [bracket(m, n, 2*i, 2*j, 2*k) for m, n in pairs]
        require(not any(restricted(row)), ('all even', r, i, j, k))
    for i in range(r):
        row = [bracket(m, n, 2*i+1, 0, 2*(r-i)-1) for m, n in pairs]
        require(not any(restricted(row)), ('boundary', r, i))
    insertion = []
    for a, b, c in triples(r-3):
        left, middle, right = (coordinates[a+1, b, c], coordinates[a, b+1, c],
                               coordinates[a, b, c+1])
        row = [(a+1)*x+(b+1)*y+(c+1)*z for x, y, z in zip(left, middle, right)]
        insertion.append(restricted(row))
    remainder = nullspace(insertion, len(relations))
    require(not remainder, ('unremoved depth', r, remainder))
    return r, size, len(relations), len(relations)-len(remainder)


@cache
def wave_symbol():
    """Products with signs (1,+/-1,+/-1,+/-1); return half-indices."""
    terms = {(0,)*4: 1}
    for tail in product((-1, 1), repeat=3):
        result = defaultdict(int)
        for powers, coefficient in terms.items():
            for i, sign in enumerate((1,)+tail):
                key = list(powers)
                key[i] += 1
                result[tuple(key)] += coefficient*sign
        terms = {key: value for key, value in result.items() if value}
    require(all(all(d % 2 == 0 for d in key) and sum(key) == 8 for key in terms),
            'Q3 parity')
    return [(tuple(d//2 for d in key), value) for key, value in terms.items()]


@cache
def wave_image(key):
    """Apply Q3 to x0*x3*X^key exactly (Xi=xi^2)."""
    exponents = tuple(2*power + int(i in (0, 3)) for i, power in enumerate(key))
    image = []
    for offsets, factor in wave_symbol():
        target = tuple(n-d for n, d in zip(key, offsets))
        if min(target) >= 0:
            for actual, loss in zip(exponents, offsets):
                factor *= falling(actual, 2*loss)
            image.append((target, factor))
    return image


def simplex(total, size):
    if size == 1:
        yield (total,)
        return
    for head in range(total+1):
        for other in simplex(total-head, size-1):
            yield (head,)+other


def triple_three_columns(r):
    """One column per product of adjacent differences on each face J."""
    for mask in range(4):
        interior = tuple(i for i in (1, 2) if mask & (1 << (i-1)))
        indices = (0,)+interior+(3,)
        size = len(indices)-1
        for differences in simplex(r-size, size):
            column = defaultdict(int)
            for left in product(*(range(n+1) for n in differences)):
                powers = [0, int(1 in interior), int(2 in interior), 0]
                coefficient = 1
                for i, (n, k) in enumerate(zip(differences, left)):
                    powers[indices[i]] += k
                    powers[indices[i+1]] += n-k
                    coefficient *= comb(n, k)*(-1)**(n-k)
                for target, factor in wave_image(tuple(powers)):
                    column[target] += factor*coefficient
            yield column


def finite_rank(r, prime):
    basis = {}
    count = 0
    for column in triple_three_columns(r):
        count += 1
        work = {key: value % prime for key, value in column.items() if value % prime}
        while work:
            pivot = max(work)
            factor = work[pivot]
            if pivot not in basis:
                inverse = pow(factor, -1, prime)
                basis[pivot] = {key: value*inverse % prime for key, value in work.items()}
                break
            for key, value in basis[pivot].items():
                change = (work.get(key, 0)-factor*value) % prime
                if change:
                    work[key] = change
                else:
                    work.pop(key, None)
        require(work, ('rank failure', prime, r, count))
    require(len(basis) == count == comb(r+1, 2), ('wrong columns', r, count))
    return count


def projected_bound(k, weight):
    """Single indecomposable weight and minimum Lie length bounds, (F)."""
    cap = (weight-k)//2
    if k == 1:
        cap = 1
    elif k == 2:
        cap = min(cap, weight//4+1)
    elif k == 3:
        cap = min(cap, (2*weight+25)//5)
    else:
        numerator = 2**(k-1)-1
        cap = min(cap, k + (weight-k)*numerator//(2**k-1) + numerator)
    return cap-(cap-weight) % 2


def verify_bounds(until=2048):
    """Check multiplicity loss algebra, thresholds and all-weight envelope."""
    envelope = 1
    for weight in range(3, until+1):
        for k in range(1+int(weight % 2 == 0), weight//3+1, 2):
            if (weight-k)//2 <= envelope:
                break
            envelope = max(envelope, projected_bound(k, weight))
        trial = 1
        while trial + 2*(2**trial-1)*(trial+2**(trial-1)-1) <= weight:
            require(envelope <= (weight-trial)//2, ('threshold', weight, trial))
            trial += 1
        if weight % 4 == 1 and weight >= 69:
            require(projected_bound(3, weight) <= (weight-7)//2, ('odd bound', weight))
        if weight in (100, 500, 1000, 2000):
            print('envelope F', weight, envelope)
    for q in range(8):
        for chosen in combinations((1, 1, 1, 1, 2, 2, 2), q):
            require(6*q-sum(chosen) <= 32, ('seven-point loss', chosen))
    print('PASS: seven-point losses and numerical envelope through', until)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-r', type=int, default=32)
    parser.add_argument('--prime', type=int, default=1000033)
    args = parser.parse_args()
    require(args.prime in (1000003, 1000033), 'use either of the two certificate primes')
    require(args.max_r >= 4, 'max-r must be at least 4')
    print('weight  r  pairs  depth2-kernel  insertion-rank')
    for r in range(4, args.max_r+1, 2):
        print(f'{2*r+2:6}', *check(r))
    print('PASS: exact cuts, wave, depth-two boundary, insertion')
    print('Triple-3 certificate, prime', args.prime)
    for r in range(19, 32, 2):
        print(f'weight {2*r+3}, r={r}, rank={finite_rank(r, args.prime)}')
    verify_bounds()
