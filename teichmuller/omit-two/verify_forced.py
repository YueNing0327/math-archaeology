"""Finite checks for forced.md, standard library, Python 3.11+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def check(condition, details):
    if not condition:
        raise ArithmeticError(details)


def arcs(cycle):
    return tuple(zip(cycle, cycle[1:] + cycle[:1]))


def support(cycles):
    return {e for cycle in cycles for e in arcs(cycle)}


def flow(cycles):
    return Counter(e for cycle in cycles for e in arcs(cycle))


def cap(r):
    return (r+2)**2//4


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for i in range(1, total-length+2):
            for tail in compositions(total-i, length-1):
                yield (i,) + tail


def layers(sizes):
    offset = 0
    groups = []
    for k in sizes:
        groups.append(tuple(range(offset, offset+k)))
        offset += k
    return groups


@lru_cache(None)
def block(rows, cols):
    """All bipartite arc patterns meeting each row and each column."""
    edges = tuple(product(rows, cols))
    result = []
    for mask in range(1, 1 << len(edges)):
        selected = tuple(e for i,e in enumerate(edges) if mask >> i & 1)
        if len(set(x for x,_ in selected)) != len(rows):
            continue
        if len(set(y for _,y in selected)) != len(cols):
            continue
        result.append(selected)
    return result


def simple_cycles(vertices, edges):
    out = [[] for _ in range(vertices)]
    for a,b in edges:
        out[a].append(b)

    def extend(path):
        for j in out[path[-1]]:
            if j == path[0]:
                yield path
            elif j > path[0] and j not in path:
                yield from extend(path+(j,))

    for i in range(vertices):
        yield from extend((i,))


def rank(cycles):
    """Elimination over the rationals, using integer row combinations."""
    basis = {}
    for c in cycles:
        row = dict.fromkeys(arcs(c), 1)
        while row:
            p = min(row)
            if p not in basis:
                basis[p] = row
                break
            other = basis[p]
            row = {e: other[p]*row.get(e,0)-row[p]*other.get(e,0)
                   for e in set(row) | set(other)}
            row = {e: value for e,value in row.items() if value}
    return len(basis)


def components(v, edges):
    cls = list(range(v))
    for a,b in edges:
        old,new = cls[b],cls[a]
        if old != new:
            cls = [new if i == old else i for i in cls]
    return len(set(cls))


def signature(n, cycles):
    omissions = [set(range(n))-set(c) for c in cycles]
    check(all(len(p)==2 for p in omissions), omissions)
    degrees = Counter(i for pair in omissions for i in pair)
    return tuple(sorted(degrees.values()))


SHAPES = {
    (1,1), (1,1,1,1), (1,1,2), (2,2,2), (1,1,2,2), (2,2,2,2)
}


def exhaust():
    visited = accepted = saturated = 0
    shapes = {n:set() for n in (5,6,7)}
    for v in range(3,8):
        for m in range(3,v+1):
            for sizes in compositions(v,m):
                rows = layers(sizes)
                options = [block(a,b) for a,b in zip(rows,rows[1:]+rows[:1])]
                for blocks in product(*options):
                    visited += 1
                    edges = tuple(e for cover in blocks for e in cover)
                    rings = list(simple_cycles(v, edges))
                    if any(len(c)!=m for c in rings) or support(rings)!=set(edges):
                        continue
                    if rank(rings)!=len(rings):
                        continue
                    accepted += 1
                    count = len(rings)
                    check(count==len(edges)-v+components(v,edges), (sizes,edges))
                    check(count<=cap(v-m), ("bound", sizes,edges))
                    if count==cap(v-m):
                        saturated += 1
                        big = {i for i,s in enumerate(sizes) if s>1}
                        check(len(big)<=2 and (len(big)<2 or
                              any((i+1)%m in big for i in big)), ("layers",sizes))
                        check(sorted(sizes)[-1]-sorted(sizes)[-2]<=1, sizes)
                        check(len(edges)==sum(len(a)*len(b) for a,b in
                              zip(rows,rows[1:]+rows[:1])), ("complete", sizes))
                    if v<=m+2 and m+2 in shapes:
                        shapes[m+2].add(signature(m+2,rings))
    check(all(s==SHAPES for s in shapes.values()), shapes)
    print(f"Cyclic layers through v=7: {visited} graphs, {accepted} eligible,"
          f" {saturated} at the sharp bound; six nonempty omission graphs for n=5..7.")

def constructions():
    cases = private = complete_checks = 0
    for n in range(3,25):
        all_edges = set(permutations(range(n),2))
        unit = flow(combinations(range(n),2))
        check(set(unit)==all_edges and set(unit.values())=={1}, n)
        ambient = list(simple_cycles(n, all_edges)) if n <= 7 else None
        for m in range(3,n+1):
            r = n-m
            a = (r+2)//2
            b = r+2-a
            groups = layers((a,b)+(1,)*(m-2))
            family = list(product(*groups))
            check(len(family)==cap(r), (n,m))
            graph = support(family)
            check(set(simple_cycles(n,graph))==set(family), (n,m))
            omitted = {frozenset(range(n)).difference(c) for c in family}
            check(len(omitted)==len(family), (n,m))
            base = flow(family)
            scale = n*(n-1)
            q = Counter({e:scale*base[e]+unit[e] for e in all_edges})
            missing = all_edges-graph
            check(min(q.values())>0, (n,m))
            for c in family:
                gate = c[:2]
                check(base[gate]==1 and q[gate]-sum(q[e] for e in missing)>0,
                      ("strict floor",n,m,gate))
                private += 1
            if ambient is not None:
                # The gate score is positive only on its assigned cycle.
                for c in ambient:
                    used = set(arcs(c))
                    outside = len(used & missing)
                    for h in family:
                        score = int(h[:2] in used)-outside
                        check((score>0)==(c==h), ("gate score",n,m,c,h))
                        complete_checks += 1
            cases += 1
    print(f"n=3..24: {cases} complete-layer equality cases; {private} private"
          f" edges with positive floors; {complete_checks} ambient cycle scores.")


def six():
    left = [(1,2,3,4),(1,3,5)]
    right = [(1,2,3,5),(1,3,4)]
    base = flow(left)
    check(base==flow(right) and len(base)==7,"six-vertex identity")
    vertices = set(range(1,7))
    unit = flow(combinations(vertices,2))
    q = Counter({e:30*base[e]+1 for e in unit})
    targets = {tuple(c) for c in (left[0],right[0])}
    missing = set(unit)-set(base)
    check(len(missing)==23 and q[1,2]-sum(q[e] for e in missing)==8, "bound")
    for c0 in simple_cycles(6,permutations(range(6),2)):
        c = tuple(i+1 for i in c0)
        edges = set(arcs(c))
        check(((1,2) in edges and not edges & missing)==(c in targets), c)
    for pair in combinations(vertices,2):
        check(any(not any(vertices.difference(c)==set(pair) for c in decomp)
                  for decomp in (left,right)), pair)
    print("Six vertices: individual zero costs, joint lower bound 8 on 30q^0 + J.")


if __name__ == "__main__":
    exhaust()
    constructions()
    six()
