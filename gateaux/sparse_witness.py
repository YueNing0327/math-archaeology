"""A rational sparse witness by adjugate descent. No eigensolvers or face search.
The input Gram must be positive on sum-zero directions; weights are positive.
"""
from fractions import Fraction as Q
from math import gcd, lcm
from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("failed exact certificate")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def times(A, x):
    return [dot(row, x) for row in A]


def value(A, x):
    return dot(x, times(A, x))


def integers(xs):
    den = lcm(*(x.denominator for x in xs))
    return den, [int(x*den) for x in xs]


def scaled(A):
    d, vals = integers([a for row in A for a in row])
    n = len(A)
    return d, [vals[i:i+n] for i in range(0, n*n, n)]


def newton(A, k):
    """Return e_0,...,e_k and [t^(n-k-1)] adj(tI+A), for k<n."""
    n = len(A)
    I = range(n)
    T = [[int(i == j) for j in I] for i in I]
    e = [1]
    for r in range(1, k+1):
        cols = list(zip(*T))
        Z = [[dot(row, col) for col in cols] for row in A]
        c, rem = divmod(sum(Z[i][i] for i in I), r)
        require(rem == 0)
        e.append(c)
        T = [[(c if i == j else 0)-Z[i][j] for j in I] for i in I]
    return e, T


def right(A, w):
    return [[a*b for a, b in zip(row, w)] for row in A]


def centered(gram, p):
    g = times(gram, p)
    s = dot(g, p)
    return [[a-g[i]-g[j]+s for j, a in enumerate(row)]
            for i, row in enumerate(gram)]


def all_singular(B, labels, k):
    """For invertible one-negative restrictions only. Test all principal k-minors."""
    J = len(labels)
    require(J >= k+1 >= 3)
    if J == k+1:
        _, A = scaled([[B[i][j] for j in labels] for i in labels])
        _, adj = newton(A, k)
        return all(adj[i][i] == 0 for i in range(J))
    if any(B[i][i] <= 0 for i in labels):
        return False
    a = labels[0]
    for u, i in enumerate(labels):
        for j in labels[u+1:]:
            if ((k-1)*B[i][j])**2 != B[i][i]*B[j][j]:
                return False
            if i != a and B[a][i]*B[i][j]*B[j][a] >= 0:
                return False
    return True


def witness(gram, p, k, price, seek_strict=False, discount=0):
    """A nonzero discount is for certified inputs satisfying (3) only."""
    n = len(p)
    labels = list(range(n))
    require(2 <= k < n and all(a > 0 for a in p) and sum(p) == 1)
    require(all(len(a) == n for a in (gram, price, *gram)))
    require(all(gram[i][j] == gram[j][i] for i in labels for j in labels))
    G = centered(gram, p)
    scale, A = scaled(right(G, p))
    e, _ = newton(A, n-1)
    require(all(a > 0 for a in e) and not any(times(G, p)))
    F = Q(e[k], scale*e[k-1])
    beta = [b+F-discount-dot(price, p) for b in price]
    B = [[G[i][j]-Q(beta[i]+beta[j], 2) for j in labels] for i in labels]
    _, A = scaled(right(B, p))
    _, weights = integers(p)
    u = weights[:]
    path = []
    strict = len(set(beta)) > 1
    while len(labels) > k:
        I = range(len(labels))
        S = [[A[i][j] for j in labels] for i in labels]
        e, T = newton(S, k)
        H = [[weights[labels[i]]*t for t in T[i]] for i in I]
        require(all(H[i][j] == H[j][i] for i in I for j in I))
        require(e[k] < 0 if strict else e[k] <= 0)
        i = min(I, key=lambda j: Q(H[j][j], u[j]**2))
        require(H[i][i] < 0 if e[k] < 0 else H[i][i] <= 0)
        if seek_strict and H[i][i] == 0 and len(labels) > k+1:
            require(all(H[j][j] == 0 for j in I))
            for j in I:
                if not all_singular(B, labels[:j]+labels[j+1:], k):
                    i = j
                    break
        strict = H[i][i] < 0
        v = [H[i][j]*u[i]-H[i][i]*u[j] for j in I if j != i]
        require(min(v) > 0)
        g = gcd(*v)
        u = [t//g for t in v]
        path.append(labels.pop(i))

    q = [Q(0)]*n
    for i, a in zip(labels, u):
        q[i] = Q(a, sum(u))
    f = value(G, q)
    margin = F-discount+dot(price, q)-dot(price, p)-f
    require(sum(q) == 1 and min(q) >= 0 and sum(t > 0 for t in q) == k)
    require(margin == -value(B, q))
    require(margin > 0 if strict else margin == 0)
    return q, F, f, margin, path


def example():
    n = 6
    p = [Q(1, 6)]*n
    r = [2, 2, 2, 1, 1, 1]
    M = [[1+(3*(i == j)-1)*a*b for j, b in enumerate(r)]
         for i, a in enumerate(r)]
    for b in ([0]*n, [2, -1, 0, 4, 0, -5]):
        q, F, f, margin, path = witness(M, p, 3, b)
        require(F == 1 and f >= 1)
        require(margin > 0 if any(b) else margin == 0)
        print('6->3 price', b, 'drop (1-based)', [i+1 for i in path])
        print('q', ' '.join(map(str, q)), 'F', F, 'cost', f, 'slack', margin)

    # Repeat with two orthogonal blocks on axes, now not an extremizer.
    M = [[int(i == j)*(1 if i < 3 else 4) for j in range(n)] for i in range(n)]
    q, F, f, margin, path = witness(M, p, 3, [0]*n)
    require(margin > 0)
    print('6->3 weighted axes: q', ' '.join(map(str, q)), 'F', F, 'cost', f,
          'slack', margin)


def test():
    rng = Random(1703)
    count = 0
    for n in range(3, 13):

        for k in range(2, n):
            I = range(n)
            points = [[rng.randint(-3, 3) for _ in range(n)] for i in I]
            A = [[dot(v, w)+int(i == j) for j, w in enumerate(points)]
                 for i, v in enumerate(points)]
            w = [rng.randint(1, 12) for _ in I]
            p = [Q(a, sum(w)) for a in w]
            for price in ([0]*n, [rng.randint(-80, 80) for _ in I]):
                witness(A, p, k, price)
                count += 1
            simplex = [[n*int(i == j)-1 for j in I] for i in I]
            q, F, f, margin, _ = witness(simplex, [Q(1, n)]*n, k, [0]*n)
            require(F == f == Q(n-k, k) and margin == 0 and max(q) == Q(1, k))
            count += 1
    print('Exact tests for 3<=n<=12, 2<=k<n:', count)
    n, k = 24, 12
    A = [[int(i == j)*(1+i) for j in range(n)] for i in range(n)]
    out = witness(A, [Q(1, n)]*n, k, list(range(n)))
    print('24->12: updates', len(out[-1]), 'strict slack', out[3] > 0)


if __name__ == '__main__':
    example()
    test()
