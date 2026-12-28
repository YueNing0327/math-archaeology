"""Exact sparse probability bags from a rational Gram matrix. Standard Python 3.10+.

Run with no argument for the examples, or pass a JSON file containing G, p, k.
Entries may be integers, finite decimals or strings such as "3/7".
The returned mixture certifies an upper bound, not necessarily optimality.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import sys

ZERO, ONE = Q(0), Q(1)


def check(ok, message='certificate failed'):
    if not ok:
        raise ValueError(message)


def number(x):
    if isinstance(x, (float, bool)) or not isinstance(x, (int, str, Q)):
        raise ValueError('use integer, exact fraction, or decimal string')
    return Q(x)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), ZERO)


def vec(A, x):
    return tuple(dot(row, x) for row in A)


def form(A, x):
    return dot(x, vec(A, x))


def mul(A, B):
    columns = list(zip(*B, strict=True))
    return [vec(columns, row) for row in A]


def indices(A):
    return range(len(A))


def unit(n, k):
    return tuple(ONE if i == k else ZERO for i in range(n))


def active(x):
    return tuple(i for i, w in enumerate(x) if w)


def block(A, J):
    return [[A[i][j] for j in J] for i in J]


def psd(A):
    """Exact positive semidefinite test, including singular Gram matrices."""
    check(all(A[i][j] == A[j][i] for i in indices(A) for j in range(i)),
          'Gram must be symmetric')
    while A:
        d, v = A[0][0], A[0][1:]
        check(d >= 0, 'Gram is not positive semidefinite')
        if d == 0:
            check(not any(v), 'zero diagonal with nonzero row')
            A = [row[1:] for row in A[1:]]
        else:
            A = [[x-a*b/d for x, b in zip(row[1:], v)]
                 for row, a in zip(A[1:], v)]


def inverse_or_relation(A):
    """Symmetric PSD input. Return either its inverse or one null vector."""
    n = len(A)
    rows = [list(row) + list(unit(n, i)) for i, row in enumerate(A)]
    for k in range(n):
        a = rows[k][k]
        if not a:
            z = tuple(rows[k][n:])
            check(any(z) and not any(vec(A, z)))
            return None, z
        check(a > 0)
        rows[k] = [v/a for v in rows[k]]
        for i in range(n):
            if i != k:
                t = rows[i][k]
                rows[i] = [x-t*y for x, y in zip(rows[i], rows[k])]
    return [tuple(row[n:]) for row in rows], None


def centred(G, p):
    a = vec(G, p)
    h = dot(p, a)
    return [[v-a[i]-a[j]+h for j, v in enumerate(row)]
            for i, row in enumerate(G)]


def bound(H, p, k):
    """F_k and a tangent price, via elementary symmetric polynomials."""
    A = [[p[i]*v for v in row] for i, row in enumerate(H)]
    B = A
    e, diag, traces = [ONE], [], []
    for j in range(1, k+1):
        diag.append(tuple(B[i][i] for i in indices(B)))
        traces.append(sum(diag[-1]))
        e.append(sum((-1)**r*e[j-1-r]*traces[r] for r in range(j))/j)
        check(e[-1] >= 0)
        if not e[-1]:
            return ZERO, None
        if j < k:
            B = mul(B, A)

    def partial(j, i):
        return sum((-1)**r*e[j-1-r]*diag[r][i] for r in range(j))/p[i]

    F = e[k]/e[k-1]
    theta = tuple((partial(k, i)-F*partial(k-1, i))/e[k-1] for i in indices(p))
    check(dot(theta, p) == F)
    return F, theta


def mean_preserving(G, p, k):
    """Rank below k: peel a same-mean bag at each step, without a branching tree."""
    left = list(p)
    bags = []
    while any(left):
        q = [w/sum(left) for w in left]
        while len(active(q)) > k:
            J = active(q)
            A = [[1+G[i][j] for j in J] for i in J]
            _, d = inverse_or_relation(A)
            check(d is not None and sum(d) == 0)
            t = min(q[i]/v for i, v in zip(J, d) if v > 0)
            for i, v in zip(J, d):
                q[i] -= t*v
        t = min(b/a for b, a in zip(left, q) if a)
        bags.append((t, tuple(q)))
        left = [b-t*a for b, a in zip(left, q)]
    return bags


def cells(H, k):
    """All nontrivial independent faces and their normal equations."""
    for m in range(2, k+1):
        for J in combinations(indices(H), m):
            j, *tail = J
            b = tuple(H[i][j]-H[j][j] for i in tail)
            D = [[H[i][a]-H[j][a]-u for a in tail] for i, u in zip(tail, b)]
            inv, _ = inverse_or_relation(D)
            if inv is not None:
                yield J, inv, b


def candidates(faces, beta):
    for J, inv, b in faces:
        j, *tail = J
        rhs = tuple((beta[i]-beta[j])/2-u for i, u in zip(tail, b))
        t = vec(inv, rhs)
        if min(t) <= 0 or sum(t) >= 1:
            continue
        q = [ZERO]*len(beta)
        q[j] = 1-sum(t)
        for i, v in zip(tail, t):
            q[i] = v
        yield tuple(q)


def price(H, faces, beta):
    """Global minimum of q.H.q - beta.q on the k-skeleton."""
    def reduced(q):
        return form(H, q)-dot(beta, q)

    i = min(indices(beta), key=lambda i: H[i][i]-beta[i])
    best = (H[i][i]-beta[i], unit(len(H), i))
    for q in candidates(faces, beta):
        best = min(best, (reduced(q), q))
    return best


class Master:
    """Exact equality-form simplex with Bland's rule; vertices form basis 0."""
    def __init__(self, H, p):
        self.H, self.p = H, p
        self.points, self.seen, self.cost = [], set(), []
        self.basis = list(indices(p))
        self.Binv = [unit(len(p), i) for i in indices(p)]
        self.pivots = 0
        for q in self.Binv:
            self.add(q)

    def add(self, q):
        if q in self.seen:
            return False
        check(sum(q) == 1 and min(q) >= 0)
        self.seen.add(q)
        self.points.append(q)
        self.cost.append(form(self.H, q))
        return True

    def solve(self):
        while True:
            w = vec(self.Binv, self.p)
            check(min(w) >= 0 and sum(w) == 1)
            z = [self.cost[i] for i in self.basis]
            beta = vec(zip(*self.Binv), z)
            j = next((i for i, q in enumerate(self.points)
                      if self.cost[i] < dot(beta, q)), None)
            if j is None:
                check(dot(z, w) == dot(beta, self.p))
                return beta, [(t, self.points[i]) for t, i in zip(w, self.basis) if t]
            d = vec(self.Binv, self.points[j])
            a = min((w[i]/t, self.basis[i], i) for i, t in enumerate(d) if t > 0)[2]
            self.basis[a] = j
            row = tuple(v/d[a] for v in self.Binv[a])
            for i in indices(d):
                if i != a and d[i]:
                    self.Binv[i] = tuple(x-d[i]*y for x, y in zip(self.Binv[i], row))
            self.Binv[a] = row
            self.pivots += 1


def economical(H, beta, q, reduced):
    """Snap one priced bag to short dyadic weights; keep at least half the violation."""
    check(reduced < 0)
    d = 2
    while True:
        a = [(x*d)//1 for x in q]
        order = sorted(active(q), key=lambda i: a[i]-d*q[i])
        for i in order[:d-sum(a)]:
            a[i] += 1
        z = tuple(Q(x, d) for x in a)
        if form(H, z)-dot(beta, z) <= reduced/2:
            return z
        d *= 2


def finite_allocation(H, p, k, F, theta, preload):
    faces = list(cells(H, k))
    lp = Master(H, p)
    # A zero minimum certifies equality. Include every such rational contact.
    gap = min(lp.cost[i]-theta[i] for i in indices(p))
    for q in candidates(faces, theta):
        reduced = form(H, q)-dot(theta, q)
        gap = min(gap, reduced)
        if not reduced:
            lp.add(q)
    check(gap <= 0)
    if preload:
        for q in candidates(faces, (ZERO,)*len(p)):
            lp.add(q)
    initial = len(lp.points)
    history = []
    while True:
        beta, bags = lp.solve()
        history.append(dot(beta, p))
        if history[-1] <= F:
            # A lower certificate is optional, not used to claim general optimality.
            # At exact equality the tangent may be preferable to a degenerate basis.
            if gap == 0:
                check(history[-1] == F)
            exact = gap == 0 or price(H, faces, beta)[0] == 0
            return bags, dict(initial=initial, pricing=len(history)-1,
                              pivots=lp.pivots, first=history[0],
                              equality=gap == 0, optimality_verified=exact)
        check(gap < 0)
        value, q = price(H, faces, beta)
        check(value <= F-history[-1] < 0)
        check(lp.add(economical(H, beta, q, value)))


def verify(G, p, k, bags, target):
    """Validate the returned list from the original Gram, without simplex internals."""
    check(0 < len(bags) <= len(p))
    mean = [ZERO]*len(p)
    loss = ZERO
    for w, q in bags:
        check(w > 0 and len(q) == len(p) and min(q) >= 0)
        check(sum(q) == 1 and len(active(q)) <= k)
        mean = [a+w*x for a, x in zip(mean, q)]
        loss += w*form(G, [x-y for x, y in zip(q, p)])
    check(tuple(mean) == tuple(p))
    check(sum(w for w, q in bags) == 1 and ZERO <= loss <= target)
    return loss


def allocate(G, p, k, preload=False):
    """Return [(probability, bag)], F_k, actual variance and diagnostic counters."""
    p = tuple(map(number, p))
    G = [list(map(number, r)) for r in G]
    check(p and min(p) >= 0 and sum(p) == 1, 'invalid probabilities')
    check(type(k) is int and k >= 1, 'k must be a positive integer')
    check(len(G) == len(p) and all(len(r) == len(p) for r in G), 'wrong Gram size')
    psd(G)
    J = active(p)
    g, y = block(G, J), tuple(p[i] for i in J)
    check(type(preload) is bool)
    info = dict(initial=0, pricing=0, pivots=0, first=ZERO,
                equality=True, optimality_verified=True)
    H = centred(g, y)
    if len(J) <= k:
        bags, F = [(ONE, y)], ZERO
    elif k == 1:
        bags = [(w, unit(len(y), i)) for i, w in enumerate(y)]
        F = sum(w*H[i][i] for i, w in enumerate(y))
    else:
        F, theta = bound(H, y, k)
        if theta is None:
            bags = mean_preserving(g, y, k)
        else:
            bags, info = finite_allocation(H, y, k, F, theta, preload)
    if not info['initial']:
        info['initial'] = len(bags)
        info['first'] = F
    out = []
    for w, q in bags:
        z = [ZERO]*len(p)
        for i, x in zip(J, q):
            z[i] = x
        out.append((w, tuple(z)))
    value = verify(G, p, k, out, F)
    return out, F, value, info


def pair_of_triangles():
    G = [[9 if i == j < 3 else 3 if i == j else
          -3 if i < 3 and j < 3 else 0 if i >= 3 and j >= 3 else -1
          for j in range(6)] for i in range(6)]
    return G, [Q(1, 6)]*6, 3


def display(name, G, p, k, preload=False):
    bags, F, v, info = allocate(G, p, k, preload)
    print(name)
    print('  F:', F, 'attained average square:', v, 'bags:', len(bags))
    print('  V=F:', info['equality'], 'optimality verified:', info['optimality_verified'])
    print('  initial columns:', info['initial'], 'initial LP:', info['first'],
          'new columns:', info['pricing'], 'pivots:', info['pivots'])
    for w, q in bags:
        print(' ', w, ':', ' '.join(map(str, q)))
    return F, v, info


def examples():
    G, p, k = pair_of_triangles()
    F, val, info = display('Two triangles, 6 to 3', G, p, k)
    check(F == val == 1 and info['equality'])
    check(not any(vec(G, p)))
    # Every triple has a nonnegative perpendicular foot of square 1.
    triples = [q for q in candidates(cells(centred(G, p), k), [ZERO]*6)
               if len(active(q)) == 3]
    check(len(triples) == 20 and all(form(G, q) == 1 for q in triples))
    print('  nearest triple checks:', len(triples))

    G = [unit(4, i) for i in range(4)]
    p = tuple(Q(x, 16) for x in (3, 4, 7, 2))
    F, val, info = display('Unequal masses, 4 to 2', G, p, 2)
    check(F == Q(309, 1424) and val == Q(25, 128) and info['pricing'] > 0)
    check(not info['equality'] and info['optimality_verified'])
    # With just two bags the four labels must form two disjoint pairs.
    pairs = []
    for i in range(1, 4):
        sets = [(0, i), tuple(j for j in range(1, 4) if j != i)]
        pairs.append(sum(sum(p[j]**2 for j in J)/sum(p[j] for j in J)
                         for J in sets)-dot(p, p))
    check(min(pairs) == Q(1599, 7040) > F)
    print('  minimum with two bags:', min(pairs))
    F0, v0, info0 = display('Same input, preloaded feet', G, p, 2, True)
    check(F0 == F and val < v0 < F and not info0['optimality_verified'])

    G = [[1, 0, 1, 0], [0, 1, 0, 0], [1, 0, 1, 0], [0, 0, 0, 2]]
    p = [Q(1, 3)]*3+[ZERO]
    F, val, _ = display('Duplicate label and unused label', G, p, 2)
    check(F == val == 0)
    check(allocate(G, p, 1)[1:3] == (Q(4, 9), Q(4, 9)))
    check(allocate(G, p, 4)[1:3] == (0, 0))
    print('All checks passed.')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        examples()
    elif len(sys.argv) == 2:
        data = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'), parse_float=Q)
        display('Input', data['G'], data['p'], data['k'], data.get('preload', False))
    else:
        raise SystemExit('Provide at most one input JSON file.')
