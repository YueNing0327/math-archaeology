"""Finite checks for upper.md (Python 3.11+, no packages)."""
from itertools import combinations, permutations, product
from random import Random


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def arcs(cycle):
    return tuple(zip(cycle, cycle[1:] + cycle[:1]))


def circuits(n):
    for length in range(2, n+1):
        for labels in combinations(range(n), length):
            for suffix in permutations(labels[1:]):
                yield (labels[0],)+suffix


def occupied(m):
    """Count local slot masks, no scoring algorithm needed."""
    indices = range(m)
    options = [set(i for i in indices if mask >> i & 1) for mask in range(1 << m)
               if all(not ((mask >> i & 1) and (mask >> ((i+1) % m) & 1))
                      for i in indices)]
    count = 0
    for first, second in product(options,repeat=2):
        allowed = []
        for i in indices:
            directions = [0]
            for arg, left, right in ((1, first, second),(-1,second,first)):
                if (i+1) % m in left or (i+2) % m in left:
                    continue
                if (i-1) % m in right or i in right:
                    continue
                directions.append(arg)
            allowed.append(directions)
        for choice in product(*allowed):
            if m >= 4 and any(x and x == -choice[(i+2)%m]
                              for i,x in enumerate(choice)):
                continue
            count += 1
            check(len(first)+len(second)+sum(int(x!=0) for x in choice)<=m,
                  ("slot bound", m, first, second, choice))
    return count


def prototype(m,b,offset=0,swap=False):
    """Formula (11), rotating the inner cycle if requested."""
    A,B = (m,m+1) if not swap else (m+1,m)
    n = m+2
    v = lambda j:(j-1+offset)%m
    y = [[0]*n for _ in range(n)]
    for j in range(1,m+1):
        y[v(j)][A] = -int(j!=m-1)
        y[A][v(j)] = int(j==1)-int(j==m)
        y[v(j)][B] = -int(j<=b and j!=b-1)
        y[B][v(j)] = int(j<b or j==b+1)-1
        for i in range(1,m+1):
            y[v(j)][v(i)] = int(j==m and i==1) if v(i)==v(j+1) else -int(i>j)
    y[B][A] = -1
    return y


def extended(m,b,rng):
    base = prototype(m,b)
    n = m+2
    # Integer scalings of the four-term example with other admissible
    # prices and penalties. Keep H unchanged and verify positivity of
    # the chosen pair of nonadjacent substitutions before using a case.
    extras = [prototype(m,rng.randrange(2,m-1),rng.randrange(m),rng.randrange(2))
              for _ in range(2)]
    y = [[11*base[i][j]+sum(e[i][j] for e in extras)
          for j in range(n)] for i in range(n)]
    mandatory = set(arcs(tuple(range(m))))
    mandatory.update([(m-2,m),(m,0),(b-2,m+1),(m+1,b)])
    for i,j in permutations(range(n),2):
        if (i,j) not in mandatory and not rng.randrange(4):
            y[i][j] -= rng.randrange(2,7)
    return y


def full_check(m,b,rng):
    n = m+2
    expected = set()
    for a,p in product((0,1),repeat=2):
        ring = list(range(m))
        if a:
            ring[-1] = m
        if p:
            ring[b-1] = m+1
        expected.add(frozenset(arcs(tuple(ring))))
    base = prototype(m,b)
    variants = [extended(m,b,rng) for _ in range(5)]
    seen = set()
    total = 0
    tight = 0
    for ring in circuits(n):
        edges = arcs(ring)
        tag = frozenset(edges)
        z = sum(base[i][j] for i,j in edges)
        if z>0:
            check(z==1 and tag in expected, ("prototype",m,b,ring,z))
            seen.add(tag)
        for variant in variants:
            score = sum(variant[i][j] for i,j in edges)
            check(score <= 13 and (len(ring)==m or score<=0), ("dual",m,b,ring))
            check((z>=0 or score<0) and (z<=0 or score>0), ("sign",m,b,ring))
            check(score < 13 or z == 1, ("top",m,b,ring))
            # y0 is integral and each arc has magnitude at most one.
            # With the original top equal to 13, theta=1/(13*(n+2))
            # is small enough for these integer-valued variants.
            residual = score*(n+2)-z
            check(residual <= 13*(n+2)-1 and (score > 0) == (residual > 0),
                  ("peeling",m,b,ring))
            tight += int(score==0)
        total += 1
    check(seen==expected, ("missing",m,b))
    return total,tight


def thresholds():
    """Check sign implications using only the single-entry bounds (8)-(10).

    Evaluate the largest possible y-score using the four separate extrema,
    even if the extrema cannot all occur in one actual pricing.
    """
    cases = comparisons = 0
    for m in range(4,10):
        for b in range(2,m-1):
            fixed = prototype(m,b)
            for d,v,gamma,rs in product(range(1,5),range(1,5),range(1,8),range(-6,5)):
                h = 4
                ts = rs+v
                if d+v<=h or ts>h or rs<d-gamma:
                    continue
                cases += 1
                for j,i in product(range(1,m+1), repeat=2):
                    p = 0 if j==m-1 else d
                    q = d if i==1 else (-h if i==m else 0)
                    r = ts if j<=b and j!=b-1 else ts-h
                    t = rs+h if i<b or i==b+1 else rs
                    W = h*int(j<i)
                    bounds = (q-p+W,t-r-h+W,t-p-h+W,q-r-gamma+W)
                    for via,upper in zip(((m,),(m+1,),(m,m+1),(m+1,m)),bounds):
                        route = (j-1,)+via+(i-1,)
                        score = int(j<i)+sum(fixed[a][c] for a,c in zip(route,route[1:]))
                        if score<0:
                            check(upper<0,("threshold",m,b,d,v,gamma,rs,j,i,via,upper))
                        comparisons += 1
    return cases,comparisons


def swaps():
    """Examine all swapped heads and compare spans with the old sum."""
    pairs = 0
    for m in range(3,65):
        def span(i):
            return (i-1)%m+1
        for d in range(1,m):
            x,y = span(2+d),span(2-d)
            check(x!=2 and y!=2 and x+y<=4+m,("AA",m,d))
            if d in (1,m-1):
                check(x+y<=4,("adjacent",m,d))
            x,y = span(2+d),span(3-d)
            check(x!=2 and y!=3 and x+y<=5+m, ("AB/A",m,d))
            if d in (1,2):
                check(x+y<=5,("adjacent AB/A",m,d))
            pairs += 2
        for d in ((0,2,-2) if m>=4 else (0,)):
            x,y = span(3+d),span(3-d)
            check(x!=2 and y!=2 and x+y<=6,("AB/BA",m,d))
            pairs += 1
    return pairs


if __name__ == "__main__":
    print(f"Local exchanges through m=64: {swaps()}.")
    print("Slot masks:", [(m,occupied(m)) for m in range(3,9)])
    print("Chart parameter sets and sign comparisons:",thresholds())
    rng = Random(182)
    cases = [full_check(m,b,rng) for m in range(4,8) for b in range(2,m-1)]
    print(f"Complete graphs n=6..9: {sum(t for t,_ in cases)} simple-cycle checks; "
          f"{sum(z for _,z in cases)} retained zero scores. PASS.")
