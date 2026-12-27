"""Exact graph certificates for examples.md. Python 3.9+, standard library.
Run python -B examples.py or pass vertex counts as arguments.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
import sys


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def edges(cycle):
    return tuple(zip(cycle, cycle[1:]+cycle[:1]))


def table(cycles):
    flow = Counter()
    for c,w in cycles:
        require(len(c)>=2 and len(set(c))==len(c) and w>0, ('simple', c,w))
        for e in edges(c):
            flow[e] += w
    return flow


def total(cycles,n):
    return sum(w for c,w in cycles if len(c)==n-1)


def base(n):
    require(n>=4, 'n>=4')
    if n==4:
        return [((1,2,3),1),((1,4),1),((2,4),1)], [
            ((1,2,4),1),((1,4,2,3),1)]
    d, p, q = n-2,n-1,n
    stem = tuple(range(1,d+1))
    return [(stem+(p,),1),((1,d,q),1)], [(stem+(q,),1),((1,d,p),1)]


def penalties(n):
    if n==4:
        return {(2,1),(3,4),(4,3)}
    d, p, q = n-2,n-1,n
    return ({(i,1) for i in range(2,d+1)}
            | {(i,j) for i in range(2,d+1) for j in range(i+2,d+1)}
            | {(i,j) for i in range(2,d) for j in (p,q)}
            | {(p,q),(q,p)})


def threshold(n):
    """A decomposition of K*q0 + J without (n-1)-cycles; K=n(n-3)/2."""
    if n==4:
        return [((1,2),1), ((1,2,3,4),1), ((1,2,4,3),1),
                ((1,4,2,3),1), ((1,3),1), ((2,3),1), ((1,4),2), ((2,4),2)]
    d,p,q = n-2,n-1,n
    stem = tuple(range(1,d+1))
    left = set(combinations(range(1,n+1),2))
    out = []

    def cut(last,i,j):
        path = stem+(last,)
        a,b = path.index(i),path.index(j)
        left.remove((i,j))
        out.append((path[a:b+1],1))
        out.append((path[b:]+path[:a+1],1))
        out.append(((1,d,q if last==p else p),1))

    for i in range(1,d+1):
        for j in range(i+2,d+1):
            cut(p,i,j)
    for last in (p,q):
        for i in range(2,d):
            cut(last,i,last)
    left.remove((p,q))
    out.extend([(stem+(p,q),1),(stem+(q,p),1),((1,d,q),1),((1,d,p),1)])
    out.extend((pair,1) for pair in sorted(left))
    return out


def score(flow,bad):
    return flow[1,2]-sum(flow[e] for e in bad)


def verify(n):
    a,b = base(n)
    original = table(a)
    require(original==table(b), (n,'two decompositions'))
    require(set(original.values())=={1} and len(original)==max(n+2,7), (n,'support'))
    require(total(a,n)==total(b,n)==1, (n,'unit conflict'))
    omitted = [{k for k in range(1,n+1) if any(len(c)==n-1 and k not in c
                for c,_ in pack)} for pack in (a,b)]
    require(omitted==[{n},{n-1}], (n,'omitted vertices'))
    bad = penalties(n)
    K = n*(n-3)//2
    require(len(bad)==K+1 and score(original,bad)==1, (n,'dual'))
    cert = threshold(n)
    require(not total(cert,n), (n,'no forbidden cycles'))
    target = Counter({e:K*original[e]+1 for e in permutations(range(1,n+1),2)})
    require(table(cert)==target, (n,'exact critical decomposition'))
    require(score(target,bad)==0, (n,'critical dual'))
    # A positive-score cycle must contain 1 -> 2, and no penalized arc.
    stack = [(1,2)]
    positive = set()
    while stack:
        path = stack.pop()
        if (path[-1],1) not in bad:
            positive.add(path)
        for j in range(3,n+1):
            if j not in path and (path[-1],j) not in bad:
                stack.append(path+(j,))
    expected = {c for c,_ in a+b if len(c)==n-1}
    require(positive==expected, (n,'positive cycles'))
    for epsilon in (F(1,2*K), F(1,K), F(2,K)):
        s = max(F(0),1-K*epsilon)
        pairs = [(e,1) for e in combinations(range(1,n+1),2)]
        mix = [(c,w*t) for pack,t in (
            (a,s/3), (b,2*s/3), (cert,min(epsilon,F(1,K))),
            (pairs,max(F(0),epsilon-F(1,K)))) if t for c,w in pack]
        flow = table(mix)
        require(flow==Counter({e:original[e]+epsilon for e in target}),
                (n,'positive family'))
        require(total(mix,n)==max(0,score(flow,bad))==s, (n,'positive optimum'))
    print(f'n={n}, support={len(original)}, K={K}, critical directed edges={len(target)}: PASS')


def small_support():
    """Independent n=4 support check. Not used to prove minimality."""
    order = list(permutations(range(1,5),2))
    bit = {e:1<<i for i,e in enumerate(order)}
    cycles = [(sum(bit[e] for e in edges(c)),c) for length in range(2,5)
              for c in permutations(range(1,5),length) if c[0]==min(c)]
    seen = 0
    for size in range(7):
        for supp in combinations(order,size):
            mask = sum(bit[e] for e in supp)
            usable = [(m,c) for m,c in cycles if m & mask == m]
            union = 0
            for m,c in usable:
                union |= m
            if union!=mask:
                continue
            tri = [c for _,c in usable if len(c)==3]
            if not any(set(a)!=set(b) for a,b in combinations(tri,2)):
                continue
            seen += 1
            if len(usable)==size-3:
                continue
            require(len(tri)==2 and any((v,u) in edges(tri[1]) for u,v in edges(tri[0])),
                    ('unexpected support',supp))
    print('n=4 supports <=6 arcs with two different omissions:',seen,'PASS')


if __name__=='__main__':
    for number in (list(map(int,sys.argv[1:])) or [4,5,6,7,8,12]):
        verify(number)
    small_support()
