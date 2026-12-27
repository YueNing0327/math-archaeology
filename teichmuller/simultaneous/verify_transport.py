"""Exact checks for transport.md: direct unit matching vs the cut formula.
Only Python 3.9+ standard libraries are needed. These finite tests do not
replace the proof for arbitrary real-valued flows.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from random import Random


def masses(m, count):
    for word in combinations_with_replacement(range(m), count):
        yield tuple(word.count(x) for x in range(m))


def score_matrix(m):
    return tuple(tuple((j-i) % m - m*int((j-i) % m == m-2)
                       for j in range(m)) for i in range(m))


def solver(m):
    matrix = score_matrix(m)

    @lru_cache(maxsize=None)
    def best(a, b):
        if not any(a):
            return 0
        i = next(i for i,x in enumerate(a) if x)
        u = a[:i] + (a[i]-1,) + a[i+1:]
        return max(matrix[i][j] + best(u, b[:j]+(y-1,)+b[j+1:])
                   for j,y in enumerate(b) if y)
    return best


def test_transport(m, count):
    best = solver(m)
    vectors = list(masses(m, count))
    strict = 0
    for a in vectors:
        for b in vectors:
            linear = sum(i*(b[i]-a[i]) for i in range(m))
            old = [sum(a[r+1:])+sum(b[:r]) for r in range(m)]
            new = [old[r]+a[r-1]-b[r-2] for r in range(m)]
            expected = linear + m*min(old+new)
            actual = best(a,b)
            if actual != expected:
                raise ArithmeticError((m,a,b,actual,expected))
            strict += min(new) < min(old)
    best.cache_clear()
    size = len(vectors)**2
    print(f'n={m+1}, mass={count}: {size} pairs, {strict} strictly cheaper than single-normal transport')
    return size


def scores(q, order):
    *v,k = order
    L = q[v[-1]][v[0]] - sum(q[k][j] for j in v[1:])
    L -= sum(q[i][j] for t,i in enumerate(v) for j in v[t+2:])
    return L,L+q[v[-2]][k]-q[k][v[-1]]


def cycle_table(n, shapes):
    q = [[0]*n for _ in range(n)]
    for c in shapes:
        for i,j in zip(c,c[1:]+c[:1]):
            q[i][j] += 1
    return q


def rotate_min(c):
    r=c.index(min(c))
    return c[r:]+c[:r]


def check_rotation():
    rng = Random(701)
    tests=0
    for n in range(4,9):
        v=tuple(range(n))
        H,K=v[:-1],v[:-2]+(v[-1],)
        for k in range(2,n+1):
            # Scores are invariant under cyclic reindexing of the test ring.
            for c in permutations(v,k):
                if c[0]!=min(c):
                    continue
                q=cycle_table(n,[c])
                L,J=scores(q,v)
                if (L>0)!=(c==H) or (J>0)!=(c in (H,K)) or max(L,J)>1:
                    raise ArithmeticError(('unit score',n,c,L,J))
                tests+=1
        for _ in range(100):
            q=cycle_table(n,[tuple(rng.sample(v,rng.randrange(2,n+1))) for _ in range(11)])
            w=tuple(rng.sample(v,n))
            h,k=w[:-1],w[-1]
            pair=[scores(q,h[i:]+h[:i]+(k,)) for i in range(n-1)]
            for i,(L,J) in enumerate(pair):
                z=h[i:]+h[:i]+(k,)
                swapped=z[:-2]+(z[-1],z[-2])
                if J!=scores(q,swapped)[1] or J!=L+pair[i-2][0]-pair[i-1][0]:
                    raise ArithmeticError(('symmetry',n,w,i))
            if n==4 and max(L for L,J in pair)>max(J for L,J in pair):
                raise ArithmeticError(('four-point reduction',w,pair))
        if n>=5:
            k=n-1
            q=cycle_table(n,[H,H,(k,0),(k,k-1,0),(k,0,1)])
            L,J=map(max,zip(*(scores(q,p) for p in permutations(v))))
            if (L,J)!=(2,1):
                raise ArithmeticError(('single-term example',n,L,J))
    print(f'PASS: {tests} unit scores, 500 rotation/swap tables, and single-term examples n=5..8.')


if __name__=='__main__':
    count=sum(test_transport(m,w) for m,w in ((3,6),(4,5),(5,5),(6,4),(7,3)))
    print(f'PASS: {count} direct transport values.')
    check_rotation()
