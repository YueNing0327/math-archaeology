"""Exact checks for balance.md. Python standard library; no floating point.

    python -B balance.py

A pair (p,q) denotes p+q*sqrt(2). In the formal calculation V=Y/2,
C=U/sqrt(2), t=x_1/2. All coefficients are integral in this basis if
the prescribed scalar correction at the very last degree is kept separate.
"""
from itertools import product


ZERO = (0, 0)
ONE = (1, 0)
ROOT = (0, 1)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(c, x):
    return c*x[0], c*x[1]


def mul(x, y):
    p, q = x
    r, s = y
    return p*r+2*q*s, p*s+q*r


def exact_div(x, y):
    """Exact Bareiss division in Z[sqrt(2)], checked in both coordinates."""
    if x == ZERO:
        return ZERO
    a, b = y
    p, q = mul(x, (a, -b))
    norm = a*a-2*b*b
    c, r = divmod(p, norm)
    d, s = divmod(q, norm)
    assert not r and not s
    return c, d


def sign(x):
    a, b = x
    if a*b >= 0:
        return (a+b > 0)-(a+b < 0)
    return (1 if a > 0 else -1)*(1 if a*a > 2*b*b else -1)


def zeros(h, k):
    return [[ZERO]*k for _ in range(h)]


def trace(matrix):
    total = ZERO
    for i, row in enumerate(matrix):
        total = add(total, row[i])
    return total


def inertia(matrix, shift=0):
    """Symmetric Bareiss elimination; count signs of determinant ratios."""
    a = [row[:] for row in matrix]
    n = len(a)
    for i in range(n):
        a[i][i] = sub(a[i][i], (shift, 0))
    previous = ONE
    negative = 0
    for k in range(n):
        if a[k][k] == ZERO:
            pivot = next((i for i in range(k+1, n) if a[i][i] != ZERO), None)
            if pivot is None:
                # If the remaining block is zero the nullity is known.
                # Otherwise replace e_i by e_i+e_j to create a diagonal.
                pair = next(((i, j) for i in range(k, n) for j in range(i+1, n)
                             if a[i][j] != ZERO), None)
                if pair is None:
                    return negative, n-k, k-negative
                pivot, j = pair
                for i in range(k, n):
                    a[pivot][i] = add(a[pivot][i], a[j][i])
                for i in range(k, n):
                    a[i][pivot] = add(a[i][pivot], a[i][j])
            a[k], a[pivot] = a[pivot], a[k]
            for row in a:
                row[k], row[pivot] = row[pivot], row[k]
        current = a[k][k]
        negative += sign(current) != sign(previous)
        for i in range(k+1, n):
            for j in range(i, n):
                num = sub(mul(current, a[i][j]), mul(a[i][k], a[k][j]))
                a[i][j] = a[j][i] = exact_div(num, previous)
        previous = current
    return negative, 0, n-negative


def full_inertia(matrix, shift=0):
    """Use the two literal direct sums to keep Bareiss integers small."""
    n = len(matrix)-4
    parts = []
    for start, end in ((0, n), (n, n+2), (n+2, n+4)):
        block = matrix[start:end]
        assert all(x == ZERO for row in block for x in row[:start]+row[end:])
        parts.append(inertia([row[start:end] for row in block], shift))
    return tuple(map(sum, zip(*parts)))


def wiring(a):
    """Each nonzero of C is (row,column,variable,coefficient).

    Variable (-1,-1) denotes t. Others are upper triangle indices of V_1.
    """
    for b in (0, a):
        for i in range(b, b+a):
            for j in range(b, i+1):
                yield i, j, (j, i), ROOT if i == j else (2, 0)
    previous = (-1, -1)
    for i, j in product(range(a), repeat=2):
        current = (i, a+j)
        yield i, a+j, current, ONE
        yield a+j, i, current, ONE
        color = 3*a-1+i-j
        yield i, color, previous, ONE
        yield a+j, color, previous, ONE
        previous = current


def check_wiring(a):
    """Expand the norm identity and every rectangular equation formally."""
    h, k = 2*a, 4*a-1
    c = [[None]*k for _ in range(h)]
    t = (-1, -1)
    chain = [t] + [(i, a+j) for i, j in product(range(a), repeat=2)]
    order = {v: i for i, v in enumerate(chain)}
    norm = {}
    for i, j, v, coeff in wiring(a):
        assert c[i][j] is None
        c[i][j] = v, coeff
        norm[v] = add(norm.get(v, ZERO), mul(coeff, coeff))
    # ||C||^2 = 2||V_1||^2 + 2t^2 - 2V_1[last]^2
    assert norm.pop(t) == (2, 0)
    for i in range(h):
        for j in range(i, h):
            expected = (2 if i == j else 4) - 2*((i, j) == chain[-1])
            assert norm.pop((i, j)) == (expected, 0)
    assert not norm
    for ell, (i, j) in enumerate(chain[1:]):
        poly = {}

        def put(u, v, coeff):
            key = tuple(sorted((u, v)))
            poly[key] = add(poly.get(key, ZERO), coeff)

        for p, q in zip(c[i], c[j]):
            if p is not None and q is not None:
                put(p[0], q[0], mul(p[1], q[1]))
        for l in range(h):
            put((min(i, l), max(i, l)), (min(l, j), max(l, j)), (-2, 0))
        assert poly.pop((chain[ell],)*2) == ONE
        for (u, v), coeff in poly.items():
            if coeff != ZERO:
                assert max(order.get(u, -1), order.get(v, -1)) > ell


def build_c(a, v1, t):
    c = zeros(2*a, 4*a-1)
    for i, j, (p, q), factor in wiring(a):
        c[i][j] = mul(factor, t if p < 0 else v1[p][q])
    return c


def accumulate(out, left, right, scale=1):
    """out += scale * left @ right."""
    for row, factors in zip(out, left):
        for x, source in zip(factors, right):
            if x == ZERO:
                continue
            for j, y in enumerate(source):
                if y != ZERO:
                    row[j] = add(row[j], times(scale, mul(x, y)))


def jet(a, limit=None):
    """Taylor coefficients of V_1,V_2 before adding t^D I/(2N).

    (Y-eta I)(I+Y)=X^2 mod t^(D+1) gives V_1=CC^T-2V_1^2,
    V_2=C^TC-2V_2^2 up to the scalar correction at degree D.
    Also check V_1 C=C V_2, so these equations give the Schur residual.
    """
    h, k = 2*a, 4*a-1
    degree = 1 << (a*a+1)
    stop = degree if limit is None else min(limit, degree)
    v1, v2 = [zeros(h, h)], [zeros(k, k)]
    c, ct = [zeros(h, k)], [zeros(k, h)]
    for d in range(1, stop+1):
        u, v, comm = zeros(h, h), zeros(k, k), zeros(h, k)
        for p in range(1, d):
            q = d-p
            accumulate(u, c[p], ct[q])
            accumulate(u, v1[p], v1[q], -2)
            accumulate(v, ct[p], c[q])
            accumulate(v, v2[p], v2[q], -2)
            accumulate(comm, v1[p], c[q])
            accumulate(comm, c[p], v2[q], -1)
        assert comm == zeros(h, k)
        assert u == list(map(list, zip(*u))) and v == list(map(list, zip(*v)))
        assert add(trace(u), trace(v)) == (4*(d == 2)-4*(d == degree), 0)
        v1.append(u)
        v2.append(v)
        c.append(build_c(a, u, ONE if d == 1 else ZERO))
        ct.append(list(zip(*c[-1])))
    for i, j in product(range(a), repeat=2):
        power = 1 << (i*a+j+1)
        assert all(v1[d][i][a+j] == ZERO for d in range(min(power, stop+1)))
        if power <= stop:
            assert v1[power][i][a+j] == ONE
    return v1, v2


def evaluate(coeff, denom, factor, cut):
    """factor * denom^D times the Taylor polynomial at t=1/denom."""
    size = len(coeff[0])
    out = zeros(size, size)
    for d, matrix in enumerate(coeff):
        for i, row in enumerate(matrix):
            for j, x in enumerate(row):
                out[i][j] = times(denom, out[i][j])
                if d <= cut:
                    out[i][j] = add(out[i][j], times(factor, x))
    return out


def pencil(a, coeff, denom, cut=None, optimal=False):
    """Full pencil at t=1/denom, scaled by 2b*denom^D (an integer).

    Optional cut truncates *all* coordinates including w and the identity
    correction, while leaving the integer scale unchanged. The default is
    b=N, sigma=1/N, omega=2. For the best leading constant take b=N+4,
    sigma=6/b, omega=1+sigma.
    """
    h, k = 2*a, 4*a-1
    n = h+k
    degree = 1 << (a*a+1)
    if cut is None:
        cut = degree
    assert len(coeff[0]) == degree+1 and 0 <= cut <= degree
    b, correction, w_term = (n+4, 6, 2*(n+10)) if optimal else (n, 1, 4*n)
    scale = 2*b*denom**degree
    t = (scale//denom, 0) if cut else ZERO
    v1, v2 = [evaluate(block, denom, 2*b, cut) for block in coeff]
    if cut == degree:
        for block in (v1, v2):
            for i, row in enumerate(block):
                row[i] = add(row[i], (correction, 0))  # sigma*t^D/2
    c = build_c(a, v1, t)
    out = zeros(2*n+4, 2*n+4)

    def put(i, j, value):
        out[i][j] = out[j][i] = value

    for offset, block in ((0, v1), (h, v2)):
        for i, row in enumerate(block):
            for j, x in enumerate(row):
                y = times(2, x)
                put(n+offset+i, n+offset+j, y)
                put(offset+i, offset+j, add(y, (scale if i == j else 0, 0)))
    for i, row in enumerate(c):
        for j, value in enumerate(row):
            put(i, n+h+j, mul(ROOT, value))
            put(h+j, n+i, mul(ROOT, value))
    w = (w_term, 0) if cut == degree else ZERO
    put(2*n, 2*n, (-scale, 0))
    put(2*n, 2*n+1, times(2, t))
    put(2*n+1, 2*n+1, times(-1, add(add(trace(v1), trace(v2)), w)))
    put(2*n+2, 2*n+2, (scale, 0))
    put(2*n+2, 2*n+3, v1[a-1][h-1])
    put(2*n+3, 2*n+3, w)
    return out


def check():
    for a in range(1, 17):
        check_wiring(a)
    print("Symbolic norm and cross-term cancellations: a=1..16")
    for a in (1, 2):
        n = 6*a-1
        degree = 1 << (a*a+1)
        coeff = jet(a)
        print(f"a={a}, matrix size={2*n+4}, D={degree}")
        exponent = 10 if a == 1 else 48
        assert full_inertia(pencil(a, coeff, 1, cut=0)) == (1, n+2, n+1)
        if a == 2:
            assert full_inertia(pencil(a, coeff, 1024)) == (6, 0, 20)
        for side in (1, -1):
            denom = side*(1 << exponent)
            matrix = pencil(a, coeff, denom)
            zero = full_inertia(matrix)
            low = full_inertia(matrix, 1)
            high = full_inertia(matrix, 4)
            truncated = full_inertia(pencil(a, coeff, denom, degree-1))
            print(f" t={side}*2^-{exponent}: at 0 {zero}, t^D/(2N) {low}, "
                  f"2t^D/N {high}; cut D-1 {truncated}")
            assert zero == low == (1, 0, 2*n+3)
            assert high == (n+1, 0, n+3)
            assert truncated == ((5, 1, 8) if a == 1 else (9, 1, 16))
        best = pencil(a, coeff, 1 << exponent, optimal=True)
        lower, upper = full_inertia(best, 10), full_inertia(best, 14)
        assert lower == (1, 0, 2*n+3) and upper[0] >= 2
        print(f" positive t, optimal jet: at 5t^D/(N+4) {lower}, "
              f"7t^D/(N+4) {upper}")


if __name__ == "__main__":
    check()
