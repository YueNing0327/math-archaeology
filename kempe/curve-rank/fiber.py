"""Exact finite checks for fiber.md. No numerical root tracking."""
from fractions import Fraction as F
from itertools import permutations
from math import gcd

if __package__:
    from .select_rank import project, rank
else:
    from select_rank import project, rank


def graph(r, s):
    """Enumerate legal partitions. Group containing real root 0 goes first."""
    result = {}
    for x in range(1, 1 << (2*r), 2):
        for y in range(1 << s):
            if x.bit_count()+2*y.bit_count() != r+s:
                continue
            labels = [0, 0]
            for j in range(2*r):
                if (x >> j ^ x >> ((j+1) % (2*r))) & 1:
                    labels[j % 2] |= 1 << (j//2)
            result[x, y] = tuple(labels)
    return result


def diameter(edges):
    """BFS on the line graph. Bitsets combine parallel transitions together."""
    simple = set(edges.values())
    if len(edges) == 1:
        return 0
    left, right = {}, {}
    for index, (i, j) in enumerate(simple):
        left[i] = left.get(i, 0) | (1 << index)
        right[j] = right.get(j, 0) | (1 << index)
    steps = 1
    target = (1 << len(simple))-1
    while any((left[i] | right[j]) != target for i, j in simple):
        a, b = left.copy(), right.copy()
        for i, j in simple:
            a[i] |= right[j]
            b[j] |= left[i]
        assert (a, b) != (left, right)
        left, right = a, b
        steps += 1
    return steps


def rotate(edge, r, h, perm):
    x, y = edge
    mask = (1 << (2*r))-1
    xx = ((x << (2*h)) & mask) | (x >> (2*r-2*h))
    yy = sum(((y >> i) & 1) << j for i, j in enumerate(perm))
    return (xx, yy) if xx & 1 else (mask ^ xx, ((1 << len(perm))-1) ^ yy)


def graph_tests():
    cases = 0
    for d in range(1, 9):
        for r in range(1, d+1):
            s = d-r
            value = diameter(graph(r, s))
            expect = int(s >= 2) if r == 1 else 2 + int(s <= r-3)
            assert value == expect
            cases += 1
    print("Edge diameters: all", cases, "patterns through degree 16.")
    cases = 0
    for r, s in [(2, 3), (2, 5), (4, 5)]:
        edges = graph(r, s)
        assert len(set(edges.values())) == 2**(2*r-2)
        for h in range(r):
            for sigma in permutations(range(s)):
                best = 2
                for e, (i, j) in edges.items():
                    new = rotate(e, r, h, sigma)
                    if e == new:
                        best = 0
                        break
                    k, l = edges[new]
                    if k == i or l == j:
                        best = 1
                assert (best == 2) == (r//gcd(r,h) % 2 == 0)
                cases += 1
    print("Loop tests:", cases, "monodromies.")


def matchings(points):
    if not points:
        yield ()
        return
    first = points[0]
    yield from matchings(points[1:])
    for i in range(1, len(points)):
        for tail in matchings(points[1:i]+points[i+1:]):
            yield ((first, points[i]),) + tail


def check_colouring():
    count = 0
    for n in range(1, 7):
        matches = tuple(matchings(tuple(range(n))))
        for first in matches:
            for last in matches:
                adj = [[] for _ in range(n)]
                for i, j in first+last:
                    adj[i].append(j)
                    adj[j].append(i)
                colour = {}
                for point in range(n):
                    if point in colour:
                        continue
                    colour[point] = 0
                    todo = [point]
                    while todo:
                        u = todo.pop()
                        for v in adj[u]:
                            if v not in colour:
                                colour[v] = 1-colour[u]
                                todo.append(v)
                            assert colour[v] != colour[u]
                count += 1
    print("Pairs of endpoint matchings:", count)


def branches(c, s, sign):
    p = [-4*s*sign, 5+2*c*sign, F(0), F(1)]
    q = [F(-5), 4*s*sign, -1-2*c*sign, F(0)]
    return [[p[i]*p[j]-q[i]*q[j] for j in range(4)] for i in range(4)]


def matrix(c, s, u, alpha):
    a, b = (branches(c, s, j) for j in (1, -1))
    assert project(a) == project(b)
    h = [[((1+u)*x+(1-u)*y)/2 for x,y in zip(v,w)] for v,w in zip(a,b)]
    term = (1-u*u)*alpha
    h[2][2] += term
    h[1][3] -= term/2
    h[3][1] -= term/2
    assert project(h) == project(a)
    return h


def eliminate(h, k):
    idx = [j for j in range(len(h)) if j != k]
    return [[h[i][j]-h[i][k]*h[j][k]/h[k][k] for j in idx] for i in idx]


def block(c, s, u, a):
    k = 1-u*u
    d, big_d = 25-16*k*s*s, 25-16*s*s
    b, e = 1+2*u*c, 8*c+2*u*a
    aa = 4*c*c+a*(5+2*u*c)-k*a*a/4+s*s*(k*e*e-40*u*e-16*big_d)/d
    off = s*(200*c-(64*u+128*c)*s*s+5*b*e)/d
    cc = a-4*c*c+16*s*s*b*b/d
    return aa, off, cc


def check_sextic():
    count = 0
    for i in range(-3, 4):
        t = F(i, 48)
        s, c = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        assert abs(s) <= F(1, 8)
        for j in range(-8, 9):
            u = F(j, 8)
            k = 1-u*u
            for a in [F(3), F(15, 4), F(4), F(5)]:
                h = matrix(c, s, u, a)
                sub = eliminate(eliminate(h, 3), 0)
                A, L, C = block(c, s, u, a)
                assert sub == [[k*A, k*L], [k*L, k*C]]
                assert A > 9 and abs(L) < F(5, 2)
                if a == 3:
                    assert A*C-L*L < 0
                if a == 5:
                    assert A*C-L*L > 0
                if not k:
                    assert rank(h) == 2
                if not s and a == 4 and k:
                    assert rank(h) == 3
                count += 1
    assert branches(F(1), F(0), 1) == branches(F(-1), F(0), -1)
    print("Rational sextic bridges:", count, "Schur comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_sextic()
    check_colouring()
    graph_tests()
