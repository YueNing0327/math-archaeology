"""Exact coefficient, rod and locality checks for slots.md (standard library).

    python -B kempe/slots.py

On |z|=1, positions are rational functions with the same denominator 1-r*z.
The tests compare coefficients, including Laurent powers for squared lengths.
They certify the prescribed motion, not uniqueness of a linkage assembly.
"""
from fractions import Fraction as Q
from itertools import product


def trim(p):
    q = list(p)
    while len(q) > 1 and not q[-1]:
        q.pop()
    return tuple(q)


def add(p, q):
    n = max(len(p), len(q))
    return trim(x+y for x, y in zip(p+(0,)*(n-len(p)), q+(0,)*(n-len(q))))


def scale(a, p):
    return trim(a*x for x in p)


def sub(p, q):
    return add(p, scale(-1, q))


def shift(p, j):
    return trim((0,)*j+p)


def hermitian(p, q):
    """Coefficients of p(z)*conjugate(q(z)) on the unit circle, over Q."""
    terms = {}
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                if y:
                    terms[i-j] = terms.get(i-j, 0)+x*y
    return {j: v for j, v in terms.items() if v}


def check_bar(u, v, length, den):
    assert length > 0
    delta = sub(v, u)
    assert hermitian(delta, delta) == hermitian(scale(length**2, den), den)


def chain(a, offset, r, last):
    """One positive chain. Each a[j-1] is the long rod in cell j.

    The point following the last cell is either its tip or a free mark.
    Return the polynomial whose real part is the endpoint's abscissa.
    """
    den, phi = (1, -r), (-r, 1)
    assert 0 < r < 1 and all(x > 0 for x in a)
    assert hermitian(phi, phi) == hermitian(den, den)
    steps = tuple(x-r*y for x, y in zip(a, a[1:]))+(last,)
    endpoint = (offset,)
    s = scale(offset, den)
    previous = None
    for j, (length, step) in enumerate(zip(a, steps), 1):
        low = shift(den, j-1)
        high = shift(den, j)
        left = add(s, scale(r*length, low))
        tip = add(s, scale(length, high))
        middle = add(left, scale(length, shift(phi, j-1)))
        assert middle == add(tip, scale(r*length, shift(phi, j)))
        vertices = (s, left, middle, tip)
        # Four rods and the crossed-branch identity; no division by sin(theta).
        for u, v, size in zip(vertices, vertices[1:]+(s,),
                              (r*length, length, r*length, length)):
            check_bar(u, v, size, den)
        assert hermitian(sub(middle, s), sub(tip, left)) == hermitian(
            scale((1-r*r)*length**2, den), den)
        if previous is not None:
            old_s, _, old_middle, old_tip = previous
            old_length = a[j-2]
            assert left == old_tip
            # Same rotation and scale for all four corresponding vertices.
            for old, new in zip(previous, vertices):
                assert scale(old_length, sub(new, s)) == scale(
                    length, shift(sub(old, old_s), 1))
            # Next middle point is on the old short-rod line. In these
            # positive-base tests it lies past the old pin, not inside it.
            assert scale(r*old_length, sub(middle, old_tip)) == scale(
                length, sub(old_middle, old_tip))
            check_bar(old_middle, middle, length-r*old_length, den)
        end = add(s, scale(step, high))
        check_bar(s, end, step, den)
        if j < len(a):
            assert 0 < step < length and length-step == r*a[j]
            check_bar(end, tip, length-step, den)
        elif step == length:
            assert end == tip
        else:
            assert 0 < step < length
            check_bar(end, tip, length-step, den)
        previous, s = vertices, end
        endpoint += (step,)
    assert s == sub(endpoint, scale(r, shift(endpoint, 1)))
    return endpoint


def chebyshev(c):
    """Convert sum c_j*T_j to ordinary powers of x, using the T recurrence."""
    total, previous, current = (c[0],), (1,), (0, 1)
    for coeff in c[1:]:
        total = add(total, scale(coeff, current))
        previous, current = current, sub(scale(2, shift(current, 1)), previous)
    return total


def extra_cell(c, r):
    """N=n+1; one-based A, using zero as a dummy entry at index 0."""
    extended = tuple(c)+(0,)
    A = [0, extended[1]-2*r*c[0]]
    A.extend(extended[j]-r*extended[j-1] for j in range(2, len(extended)))
    origin = (1+r*r)*c[0]-r*extended[1]
    return tuple(A[1:]), origin


def free_terminal(c, r):
    """No extra cell: choose an internal anchor and a free terminal reading."""
    n = len(c)-1
    assert n >= 1
    h = (n-1)//2
    anchor = min(h+2, n)  # n=1 has no internal differences to solve.
    A = [0]*(n+1)
    for j in range(anchor-1, 0, -1):
        A[j] = c[j]+r*A[j+1]
    for j in range(anchor+1, n+1):
        A[j] = (A[j-1]-c[j-1])/r
    return tuple(A[1:]), c[0]


def differential(c, r, method, H, fixed):
    """fixed=True: a^+=H+A, a^-=H. Otherwise a^+-a^-=A symmetrically."""
    A, offset = method(c, r)
    share = Q(1) if fixed else Q(1, 2)
    plus = tuple(H+share*x for x in A)
    minus = tuple(H+(share-1)*x for x in A)
    if fixed:
        assert minus == (H,)*len(A)
    if method is extra_cell:
        last_plus, last_minus = plus[-1], minus[-1]
    else:
        # A point on the terminal rod, not a new rod or one more cell.
        last_plus, last_minus = H/2+share*c[-1], H/2+(share-1)*c[-1]
    positive = chain(plus, offset, r, last_plus)
    negative = chain(minus, 0, r, last_minus)
    actual = tuple(x-y for x, y in zip(positive, negative))
    ordinary = chebyshev(c)
    if method is extra_cell:
        target = sub(scale(1+r*r, ordinary), scale(2*r, shift(ordinary, 1)))
    else:
        target = ordinary
        assert actual == tuple(c)
    assert chebyshev(actual) == target
    return actual, positive, negative


def verify_columns(n, r, method):
    """Column tests prove a linear identity and compute exact locality radii."""
    columns = [tuple(Q(i == j) for i in range(n+1)) for j in range(n+1)]
    slots = [method(c, r)[0] for c in columns]
    rows = list(zip(*slots))
    radii = [abs(i-j) for j, row in enumerate(rows, 1)
             for i, coefficient in enumerate(row) if coefficient]
    if method is free_terminal:
        h = (n-1)//2
        assert max(radii, default=0) == h and len(rows) == n
        # Telescoping forces the first and last slot together to see every
        # interior coefficient. With any smaller radius some input is missed.
        for c, A in zip(columns, slots):
            assert A[0]-r**(n-1)*A[-1] == sum(r**(j-1)*c[j] for j in range(1, n))
        if h:
            assert any(min(j-1, n-j) >= h for j in range(1, n))
    else:
        assert max(radii, default=0) <= 1 and len(rows) == n+1
    return columns, max(sum(abs(x) for x in row) for row in rows)


def verify_bases(n):
    """Sharp range certificates on the whole |c_i| <= 1 box at r=1/2."""
    r = Q(1, 2)
    columns, bound = verify_columns(n, r, extra_cell)
    rows = list(zip(*(extra_cell(c, r)[0] for c in columns)))
    assert bound <= 2

    def norm(row):
        return sum(abs(value) for value in row)

    for H, share, first, later, extension in [
            (6, 1, Q(1, 4), Q(3, 4), Q(1, 2)),
            (4, Q(1, 2), Q(5, 8), Q(7, 8), Q(3, 4))]:
        assert H-share*bound >= (4 if H == 6 else 3)
        assert H+share*bound <= (8 if H == 6 else 5)
        for j, (x, y) in enumerate(zip(rows, rows[1:]), 1):
            read = H*(1-r)-share*norm(u-r*v for u, v in zip(x, y))
            reach = H*(1-r)-share*norm(v-r*u for u, v in zip(x, y))
            assert read >= (first if j == 1 else later)
            assert reach >= extension
            if n >= 2 and j == 1:
                assert (read, reach) == (first, extension)
            if 2 <= j < n:
                assert read == later


def verify_minimax(n, r, h):
    """Sharp max |A_j| at locality h for free-terminal differences.

    A_1 must absorb the prefix invisible to A_n; the suffix invisible
    to A_1 is forced onto A_n. Split at most one coefficient between them.
    """
    assert n >= 2 and (n-1)//2 <= h < n
    indices = range(1, n)
    weight = r**(n-1)
    total = sum(r**(i-1) for i in indices)
    left = sum(r**(i-1) for i in indices if i < n-h)
    right = sum(r**(i-n) for i in indices if i > h+1)
    balanced = total/(1+weight)
    lower_bound = max(left, right, balanced)
    assert left <= total-weight*right
    remaining = max(left, min(balanced, total-weight*right))
    fractions = []
    for i in indices:
        part = min(Q(1), remaining/r**(i-1))
        fractions.append(part)
        remaining -= part*r**(i-1)
    assert remaining == 0
    assert sum(0 < part < 1 for part in fractions) <= 1

    # Columns correspond to c_1,...,c_(n-1). Both end readings are free.
    rows = [tuple((part-(i < j))*r**(i-j) for i, part in zip(indices, fractions))
            for j in range(1, n+1)]
    for j, row in enumerate(rows, 1):
        assert all(not v or abs(i-j) <= h for i, v in zip(indices, row))
        if j < n:
            assert tuple(x-r*y for x, y in zip(row, rows[j])) == tuple(i == j for i in indices)
    norms = [sum(map(abs, row)) for row in rows]
    assert max(norms) == max(norms[0], norms[-1]) == lower_bound
    if h == (n-1)//2:
        columns = [tuple(Q(i == j) for i in range(n+1)) for j in indices]
        assert sum(abs(free_terminal(c, r)[0][-1]) for c in columns) == right
    return lower_bound


def check_example():
    r = Q(1, 2)
    c = (0, 0, Q(1, 2), 0, 1)
    assert c[1]*c[3] != c[2]**2
    power = chebyshev(c)
    assert power == (Q(1, 2), 0, -7, 0, 8)

    # Four disjoint sign changes exhaust the quartic; thus all roots simple.
    grid = (-1, -r, 0, r, 1)
    values = [sum(v*x**j for j, v in enumerate(power)) for x in grid]
    assert values == [Q(3, 2), -Q(3, 4), r, -Q(3, 4), Q(3, 2)]
    assert extra_cell(c, r)[0] == (0, r, -Q(1, 4), 1, -r)
    g, pos, neg = differential(c, r, extra_cell, Q(6), True)
    assert pos == (0, Q(11, 4), Q(29, 8), Q(9, 4), Q(17, 4), Q(11, 2))
    assert neg == (0, 3, 3, 3, 3, 6)
    assert g == (0, -Q(1, 4), Q(5, 8), -Q(3, 4), Q(5, 4), -r)
    assert g == differential(c, r, extra_cell, Q(4), False)[0]
    assert free_terminal(c, r)[0] == (Q(1, 4), r, 0, 0)
    assert c == differential(c, r, free_terminal, Q(6), True)[0]
    # Neither pair of tips meets: the complex differences are z^2*(z^2+1/2)
    # and z*(z^2+1/2)*(z-r)*(1-r*z), nonzero on the entire unit circle.
    div = sub(shift(c, 1), scale(r, c))
    assert shift(g, 1) == sub(div, scale(r, shift(div, 1)))
    # First-step exception to the bound for the other interior readings.
    assert differential((1, -1, 1), r, extra_cell, Q(6), True)[1][1] == Q(1, 4)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    check_example()
    totals = {extra_cell: 0, free_terminal: 0}
    minimax_cases = 0
    for n in range(11):
        verify_bases(n)
        for r in (Q(1, 3), Q(1, 2), Q(2, 3)):
            if n >= 2:
                for h in range((n-1)//2, n):
                    verify_minimax(n, r, h)
                    minimax_cases += 1
            for method in (extra_cell, free_terminal):
                if not n and method is free_terminal:
                    continue
                columns, bound = verify_columns(n, r, method)
                if method is extra_cell and r == Q(1, 2):
                    designs = [(Q(6), True), (Q(4), False)]
                else:
                    # A coefficient-independent H; the last free mark stays
                    # inside the final rod, even for the forward recurrence.
                    designs = [(2*(bound+1)/(1-r)+2, True)]
                cases = columns + [tuple(Q((-1)**i*(i+1), n+1) for i in range(n+1))]
                if n <= 4 and r == Q(1, 2):
                    cases += list(product((-1, 1), repeat=n+1))
                for c in cases:
                    for H, fixed in designs:
                        differential(c, r, method, H, fixed)
                        totals[method] += 1
    print("All rational identities passed (n <= 10; r = 1/3, 1/2, 2/3).")
    print("Two-chain checks:", totals[extra_cell], "extra,", totals[free_terminal], "free.")
    print("Free-terminal minimax checks:", minimax_cases)
    print("r=1/2: min first/later step = 1/4, 3/4 (fixed); 5/8, 7/8 (symmetric).")
    print("T4+T2/2: four simple roots, equal abscissae but distinct tips.")


if __name__ == "__main__":
    main()
