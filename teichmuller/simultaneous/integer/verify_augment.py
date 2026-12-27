"""Exact small checks for integer-budgets.md. Run with standard Python 3.

The constructed witness is checked arc by arc. For each tested input the
lower bound is calculated independently by evaluating every permutation.
"""
from collections import Counter
from itertools import permutations, product
from random import Random


def check(condition, info):
    if not condition:
        raise ArithmeticError(info)


def flow(cycles):
    result = Counter()
    for c in cycles:
        check(len(c) >= 2 and len(set(c)) == len(c), ("not simple", c))
        result.update(zip(c, c[1:] + c[:1]))
    return result


def distance(m, i, j):
    return (j-i) % m


def route(m, i, j):
    return (m,) + tuple((i+s) % m for s in range(distance(m,i,j)+1))


def single_double(q, v, k):
    single = q[v[-1], v[0]]
    single -= sum(q[i,j] for a,i in enumerate(v) for j in v[a+2:])
    single -= sum(q[k,j] for j in v[1:])
    return single, single + q[v[-2],k] - q[k,v[-1]]


def deficit(q, t):
    result = 0
    for order in permutations(range(len(t))):
        v, k = order[:-1], order[-1]
        single, double = single_double(q, v, k)
        result = max(result, single-t[k], double-t[k]-t[v[-1]])
    return result


def check_crossings():
    # Fix first row at zero by cyclic symmetry, and allow each crossed
    # special cell independently to be saturated or not.
    cases = 0
    for m in range(4, 26):
        for b in range(1,m):
            for j,l in permutations(range(m),2):
                x, y = j, distance(m,b,l)
                u, v = l, distance(m,b,j)
                for ux, vx in product(([u,-2] if u == m-2 else [u]),
                                       ([v,-2] if v == m-2 else [v])):
                    gain = x + y - ux - vx
                    check(gain % m == 0, "nonintegral gain")
                    if gain >= 2*m:
                        check(b in (1,m-1), (m,b,j,l,ux,vx))
                if x == m-2:
                    check(-2+y-u-v < m and u != m-2 and v != m-2,
                          ("new saturated",m,b,j,l))
                cases += 1
    return cases


def check_four():
    def cycles(s):
        return [tuple(int(x) for x in c) for c in s.split()]

    H = (1,2,3)
    free = ["12","13","23","14","24","34","4123","4231","4312",
            "4132","4213","4321"]
    for j,l in enumerate(H):
        v = H[j+1:] + H[:j+1]
        for name in free:
            forbidden = (name == str(l)+"4" or
                         (name in free[-3:] and int(name[1]) != v[0]))
            check(single_double(flow(cycles(name)),v,4)[1] == -2*int(forbidden),
                  ("four-point score",v,name))

    rows = [
        ("123 14 24 34","234 14 1243","143 24 1234","124 34 1423"),
        ("123 14 4213","234 12 13 14","134 12 1423","142 13 1234"),
        ("123 4132 4213","234 12 13 1324","134 12 13 23 24","124 13 23 1342"),
    ]
    for row in rows:
        original = flow(cycles(row[0]))
        for omitted,s in enumerate(row[1:],1):
            check([10-sum(c) for c in cycles(s) if len(c)==3] == [omitted],s)
            check(flow(cycles(s)) == original,("four-point replacement",s))


def shortest_step(m, pi, t):
    """Longest walks by increasing length in the paired residual graph."""
    paths = {(i,i): (0,()) for i in range(m)}
    for length in range(1,m+1):
        next_paths = {}
        for (start,i),(score,walk) in paths.items():
            for (a,j),count in pi.items():
                if not count:
                    continue
                gain = distance(m,i,j)
                if gain == m-2 and pi[i,j] >= t[(i-1)%m]:
                    gain = -2
                weight = score + gain - distance(m,a,j)
                if (start,a) not in next_paths or next_paths[start,a][0] < weight:
                    next_paths[start,a] = (weight,walk+((i,a,j),))
        paths = next_paths
        for (start,a),(weight,walk) in paths.items():
            if start == a and weight > 0:
                check(weight == m, ("wrong gain",m,weight,walk))
                check(len(set(i for i,a,j in walk)) == length, "repeated row")
                check(len(set(j for i,a,j in walk)) == length, "repeated column")
                for i,a,j in walk:
                    pi[a,j] -= 1
                    pi[i,j] += 1
                    if distance(m,i,j) == m-2:
                        check(pi[i,j] <= t[(i-1)%m], ("over budget",m,i,j))
                return
    raise ArithmeticError(("no positive cycle",m,pi,t))


def tight_columns(m):
    standard, other = [], []
    for length in range(1,m+1):
        for path in permutations(range(m), length):
            c = (m,) + path
            if len(c) == m:
                continue
            single, double = single_double(flow([c]), tuple(range(m)),m)
            if double:
                continue
            i,j = path[0],path[-1]
            if route(m,i,j) == c:
                standard.append((i,j))
            else:
                check((i,j) == (0,m-2), ("wrong nonstandard cell",c))
                other.append(c)
    if m == 3:
        check(set(standard) == {(0,0),(0,2),(1,0),(1,1),(2,1)},standard)
    return standard,other


def replace_nonstandard(m,c):
    chords = []
    for i,j in zip(c[1:],c[2:]):
        if distance(m,i,j) != 1:
            chords.append(route(m,j,i)[1:])
    return chords


def sample(m,rng,columns):
    standard,other = columns
    H, K = tuple(range(m)), route(m,0,m-2)
    h,g = rng.randrange(1,6), rng.randrange(0,4)
    pi = Counter(rng.choices(standard,k=rng.randrange(1,13)))
    pi[0,m-2] += g
    unusual = rng.choices(other,k=rng.randrange(0,4)) if other else []
    t = [rng.randrange(0,5) for i in H] + [rng.randrange(h)]
    t[m-1] += g

    def build():
        return [H]*h + unusual + [route(m,i,j) for i,j in pi.elements()]

    q = flow(build())
    check(single_double(q,H,m)[1] == h+g, "not tight")
    lower = deficit(q,t)
    check(lower <= h-t[m], "incorrect bound")
    goal = t[m] + lower
    short = []
    steps = [0,0]
    while h > goal and unusual:
        short.extend(replace_nonstandard(m,unusual.pop()))
        pi[0,m-2] += 1
        h -= 1
        steps[0] += 1
    while h > goal:
        if m == 3:
            pi[0,0] -= 1
            pi[1,1] -= 1
            pi[0,1] += 1
            pi[1,0] += 1
        else:
            shortest_step(m,pi,t)
        h -= 1
        steps[1] += 1
    check(min(pi.values()) >= 0, "negative matching")
    out = build() + short
    check(q == flow(out), ("edge mismatch",m,q,out))
    cost = Counter(sum(range(m+1))-sum(c) for c in out if len(c) == m)
    achieved = sum(max(0,cost[i]-t[i]) for i in range(m+1))
    check(achieved == lower, ("gap",m,q,t,lower,cost))
    return steps


if __name__ == "__main__":
    check_four()
    print("Four-point scores and all nine changes of omitted vertex checked.")
    print("Pairs of entries checked:",check_crossings())
    random = Random(348579)
    for m, count in [(3,200),(4,200),(5,120),(6,60)]:
        columns = tight_columns(m)
        steps = [sample(m,random,columns) for _ in range(count)]
        print(f"n={m+1}, tables={count}, normalizations={sum(a for a,b in steps)}, "
              f"unit improvements={sum(b for a,b in steps)}")
    print("PASS: exact edge recovery and optimal budget excess on all sampled inputs.")
