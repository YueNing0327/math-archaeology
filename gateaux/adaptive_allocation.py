"""No face enumeration: exact rational bags for affinely independent points.
Use the same (Gram, p, k) convention as rational_allocation.allocate.
This is a finite algorithm, without a polynomial iteration-count guarantee.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sparse_witness import witness, all_singular, newton, right, scaled, require
from rational_allocation import (Master, economical, number, psd, centred, pair_of_triangles,
                          verify, dot)


def equal_law(B, p, k, F):
    n = len(p)
    I = range(n)
    if n == k+1:
        den, A = scaled(B)
        _, adj = newton(A, n-1)
        det = sum(A[0][j]*adj[j][0] for j in I)
        require(det < 0)
        return [(p[i], tuple(-F*den*adj[j][i]/(p[i]*det) for j in I)) for i in I]

    # Positive ratios r_i/r_0. No square roots needed.
    r = [Q(1)]+[-(k-1)*B[0][j]/B[0][0] for j in range(1, n)]
    c = k/dot(p, r)
    nu = [c*p[i]*r[i] for i in I]
    require(all(0 < w < 1 for w in nu) and sum(nu) == k)
    endpoints = [Q(0)]
    for v in nu:
        endpoints.append(endpoints[-1]+v)
    cuts = sorted({a % 1 for a in endpoints} | {Q(1)})
    bags = []
    for a, b in zip(cuts, cuts[1:]):
        w = [1/r[i] if (a-endpoints[i]) % 1 < nu[i] else Q(0) for i in I]
        require(sum(y > 0 for y in w) == k)
        bags.append(((b-a)*sum(w)/c, tuple(y/sum(w) for y in w)))
    return bags


def construct(gram, p, k):
    M = [list(map(number, row)) for row in gram]
    p = tuple(map(number, p))
    n = len(p)
    d = n-1
    require(len(M) == n and all(len(row) == n for row in M))
    require(type(k) is int and 2 <= k < n and min(p) > 0 and sum(p) == 1)
    psd(M)
    G = centred(M, p)
    s, S = scaled(right(G, p))
    e, _ = newton(S, d)
    require(min(e) > 0)
    F = Q(e[k], s*e[k-1])
    B = [[x-F for x in row] for row in G]
    if all_singular(B, list(range(n)), k):
        bags = equal_law(B, p, k, F)
        loss = verify(M, p, k, bags, F)
        require(loss == F)
        return bags, F, loss, 0

    q0, F0, f0, D, _ = witness(M, p, k, [0]*n, seek_strict=True)
    require(F0 == F and D == F-f0 > 0)
    # A short dyadic seed with at least half the strict saving keeps prices small.
    q0 = economical(G, [F]*n, q0, -D)
    D = F-dot(q0, [dot(row, q0) for row in G])
    require(D > 0)
    chi = sum((a-b)**2/b for a, b in zip(q0, p))
    ell, trace = Q(e[d], s*e[d-1]), Q(e[1], s)
    delta = min(ell/(2*k*d), D, D*D/(16*chi*trace))
    master = Master(G, p)
    master.add(tuple(q0))
    calls = 0
    while True:
        beta, bags = master.solve()
        Z = dot(beta, p)
        if Z <= F-delta/2:
            loss = verify(M, p, k, bags, F-delta/2)
            require(loss == Z < F)
            return bags, F, loss, calls
        require(Z-dot(beta, q0) > D/2)
        q, _, f, _, _ = witness(M, p, k, beta, discount=delta)
        gap = f-dot(beta, q)
        require(gap < -delta/2)

        require(master.add(economical(G, beta, tuple(q), gap)))
        calls += 1


def run():
    def show(name, A, p, k, exact):
        bags, F, loss, rounds = construct(A, p, k)
        require((loss == F) == exact)
        print(name, 'bags', len(bags), 'pricing calls after seed', rounds)
        print('  F =', F, 'loss =', loss)
    show('Two triangles', *pair_of_triangles(), True)
    for n, k in [(5, 4), (8, 3)]:
        A = [[int(i == j) for i in range(n)] for j in range(n)]
        show('Regular %d->%d' % (n, k), A, [Q(1, n)]*n, k, True)
    A = [[int(i == j) for i in range(4)] for j in range(4)]
    show('Unit axes 4->2', A, [Q(i, 16) for i in [3, 4, 7, 2]], 2, False)
    A = [[int(i == j)*(1 if i < 3 else 4) for j in range(6)] for i in range(6)]
    show('Weighted axes 6->3', A, [Q(1, 6)]*6, 3, False)

    # A tied first step where the default deletion would miss strictness.
    p = [Q(x, 86) for x in [18, 17, 17, 17, 17]]
    A = [[Q(425, 81) if i == j == 0 else -Q(25, 18) if i*j == 0
          else Q(455, 68) if i == j else Q(25, 68) if i+j == 5
          else -Q(95, 34) for j in range(5)] for i in range(5)]
    q, F, f, gap, path = witness(A, p, 3, [0]*5)
    require(F == f == 1 and path == [0, 1])
    q, F, f, gap, path = witness(A, p, 3, [0]*5, seek_strict=True)
    require(f == Q(59834513, 71900055) and path == [1, 2])
    print('Tie 5->3: default cost 1, tie-aware cost', f)
    show('Tie 5->3', A, p, 3, False)

    # Equal masses and cyclic symmetry: every initial diagonal price is zero,
    # but not every k-minor vanishes. This exercises the tie-aware descent.
    for n in [6, 12]:
        bags, F, loss, calls = cycle(n)
        print('Cycle %d->%d: bags' % (n, n//2), len(bags),
              'pricing calls after seed', calls)
        print('  F =', F, 'loss < F:', loss < F, 'loss x 1e9 floor:', loss*10**9//1)


def cycle(n):
    require(n >= 6 and n % 2 == 0)
    M = [[3 if i == j else int((i-j) % n in (1, n-1))
          for j in range(n)] for i in range(n)]
    p = [Q(1, n)]*n
    k = n//2
    G = centred(M, p)
    s, S = scaled(right(G, p))
    e, _ = newton(S, k)
    F = Q(e[k], s*e[k-1])
    B = [[x-F for x in row] for row in G]
    _, T = newton(scaled(B)[1], k)
    require(all(T[i][i] == 0 for i in range(n)))
    out = construct(M, p, k)
    require(out[1] == F > out[2])
    return out


if __name__ == '__main__':
    if sys.argv[1:] == ['--large']:
        bags, F, loss, calls = cycle(24)
        print('Cycle 24->12: bags', len(bags), 'pricing calls after seed', calls)
        print('F =', F, 'loss =', loss)
        for w, q in bags:
            print(str(w)+' :', ' '.join(map(str, q)))
    else:
        run()
