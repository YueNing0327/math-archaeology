"""Finite checks for one-sided.md. Python 3.11+, no dependencies."""
from collections import Counter
from itertools import product
from random import Random


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def edges(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def flow(records):
    result = Counter()
    for cycle, count in records:
        check(0 <= count and len(cycle) == len(set(cycle)), ("cycle", cycle, count))
        if count:
            for edge in edges(cycle):
                result[edge] += count
    return result


def supported(q, n):
    after = [[] for _ in range(n)]
    for a, b in q:
        after[a].append(b)

    def extend(path):
        for nxt in after[path[-1]]:
            if nxt == path[0]:
                yield path
            elif nxt > path[0] and nxt not in path:
                yield from extend(path + (nxt,))

    for vertex in range(n):
        yield from extend((vertex,))


def verify(m, k, rng):
    A, B = m, m+1
    H, W = tuple(range(m)), (A, B)

    def C(i, j, via):
        start = 2*(i % k)
        back = (2*j + (2 if via[-1] == A else 1)) % m
        inner = tuple((back+h) % m for h in range((start-back) % m))
        return (start,) + via + inner

    J = range(k)
    X = [C(j, j, (A,)) for j in J]
    F = [C(j-1, j, (A,)) for j in J]
    G = [C(j, j, (B,)) for j in J]
    R = [C(j, j, (A, B)) for j in J]
    S = [C(j, j, (B, A)) for j in J]
    for j in J:
        check(len(X[j]) == m and set(range(m+2))-set(X[j]) == {B, 2*j+1}, "slot")
        check(2 <= len(F[j]) <= m-2 and len(G[j]) == m+1, "short and long")
        check(len(R[j]) == m+2 and len(S[j]) == m+1, "both")
        check(flow([(X[j],1), (G[j],1), (W,1)]) == flow([(R[j],1), (S[j],1)]),
              ("two branches", m, k, j))
    check(flow([(c,1) for c in [H]+F]) == flow([(c,1) for c in X]), "rotation")
    q = flow([(c,1) for c in [H]+F+G]+[(W,k-1)])
    y = {e: 0 for e in edges(H)}
    y[m-1,0] = k
    y[A,B], y[B,A] = 0,-1
    for j in J:
        p = 2*j
        y[p,A] = y[p,B] = j+1
        y[A,(p+2)%m] = -j-k+k*(p+2 == m)
        y[B,p+1] = -j-k-1
    check(set(q)==set(y) and sum(q[e]*y[e] for e in q)==1, "support or dual")

    def score(c):
        return sum(y[e] for e in edges(c))

    for i,j in product(J, repeat=2):
        d = i-j-k*(i>j)
        check([score(C(i,j,via)) for via in ((A,), (B,), (A,B), (B,A))]
              == [d+1,d,d,d], ("score",m,k,i,j))

    total = 0
    if m <= 17:
        positive = Counter()
        for c in supported(q,m+2):
            total += 1
            if score(c)>0:
                positive[frozenset(edges(c))] += score(c)
        check(positive == {frozenset(edges(c)):score(c) for c in [H]+X},
              ("positive cycles",m,k))

    def construct(N, first, caps):
        h = min(N,first)
        need = max(N-k*h,0)
        feasible = k*first+sum(caps) >= N
        if not feasible:
            check(sum(caps)<need, "infeasible")
            return
        records = [(H,h)]
        left = N*(k-1)
        for j in J:
            x = min(need,caps[j])
            need -= x
            erased = N-h-x
            left -= erased
            records.extend([(F[j],h), (X[j],x), (G[j],N-erased),
                            (R[j],erased), (S[j],erased)])
        records.append((W,left))
        check(need==0 and flow(records)==Counter({e:N*w for e,w in q.items()}),
              ("budget",m,k,N,first,caps))

    calls = 0
    for N in [1,k-1,k,k+1,3*k+1]:
        construct(N,(N+k-1)//k,[0]*k)
        calls += 1
        for index in J:
            construct(N,0,[N*int(j==index) for j in J])
            calls += 1
        for _ in range(6):
            construct(N,rng.randrange(3),[rng.randrange(4) for _ in J])
            calls += 1
    return total,calls


if __name__=="__main__":
    tests = [(m,k) for m in range(4,26) for k in range(2,m//2+1)]
    tests += [(47,17),(52,26),(75,34),(80,40)]
    seed = Random(2267)
    num, budgets = map(sum,zip(*(verify(m,k,seed) for m,k in tests)))
    print(f"One-sided: {len(tests)} (m,k) up to m=80; {num} supported cycles "
          f"through m=17; {budgets} integer budget checks. PASS.")
