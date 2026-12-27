"""Exact finite checks for denominators.md. Python 3.11+, no packages."""
from collections import Counter
from itertools import combinations, permutations
from math import comb


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cycles(n):
    for r in range(2, n+1):
        for vertices in combinations(range(n), r):
            for tail in permutations(vertices[1:]):
                yield vertices[:1] + tail


def arcs(cycle):
    return tuple(zip(cycle, cycle[1:]+cycle[:1]))


def determinant(matrix):
    """Fraction-free elimination, including pivoting. Rows may be tuples."""
    a = [list(r) for r in matrix]
    den = sign = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            k = next((k for k in range(j+1, len(a)) if a[k][j]), None)
            if k is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[j][j]
        for k in range(j+1, len(a)):
            for l in range(j+1, len(a)):
                a[k][l], remainder = divmod(pivot*a[k][l] - a[k][j]*a[j][l], den)
                if remainder:
                    raise ArithmeticError("inexact elimination")
        den = pivot
    return sign*a[-1][-1]


def six_points():
    """Project onto eight edge coordinates; the other five form a tree."""
    ring = ("12", "14", "23", "34", "1234", "1432", "1562", "1564", "2356",
            "3564", "123564", "143562", "156234", "156432")
    edge = "12 14 15 21 23 32 34 35 41 43 56 62 64".split()
    chosen = "12 14 32 34 35 62 64 21".split()
    def vector(c):
        rc = [c[i-1]+c[i] for i in range(len(c))]
        return [rc.count(e) for e in edge]
    def add(jj):
        return [sum(col) for col in zip(*(V[j] for j in jj))]
    actual = set()
    for c in cycles(6):
        name = "".join(str(i+1) for i in c)
        if sum(vector(name)) == len(name):
            actual.add(name)
    require(actual == set(ring), ("supported cycles", actual))
    V = [vector(c) for c in ring]
    rows = [[v[edge.index(e)] for e in chosen] for v in V]
    fee = [int(len(c) == 4) for c in ring]
    free = (0,1,2,3,10,11,12,13)
    require([a+g+h-k for a,_,_,_,g,_,h,k in rows] ==
            [0,0,0,0,1,-1,-1,1,1,2,3,0,0,0], "charge modulo 3")
    for core, counts in [((4,11,13), (2,1,1,2,1,2,1,2)),
                         ((5,10,12), (1,2,2,1,2,1,2,1))]:
        decomp = [j for j,k in zip(free,counts) for _ in range(k)]
        require(add(3*core) == add(decomp), ("core", core))
    conversions = {
        (0,1,2,6,10,11,13): (7,0,2,11),
        (0,1,3,7,10,11,12): (6,1,3,10),
        (0,2,3,8,10,12,13): (6,2,3,10),
        (1,2,3,9,11,12,13): (7,2,3,11)}
    for s,t in conversions.items():
        require(add(s) == add(2*t), ("half identity",s,t))
        require(sum(fee[j] for j in s) == sum(fee[j] for j in t) == 1,
                ("half price",s))
    def dot(v,w):
        return sum(x*y for x,y in zip(v,w))
    example = (1,0,0,-3,-2,3,1,-1)
    require(all(dot(example,row) <= 2*f for row,f in zip(rows,fee)), "example dual")
    require(sum(dot(example,rows[j]) for j in next(iter(conversions))) == 2,
            "example price is one half")

    nonsingular = Counter()
    admissible = Counter()
    residues = set()
    for jj in combinations(range(14),8):
        # rows is V transpose. Cramer's rule gives y times |det|.
        basis = [rows[j] for j in jj]
        det = determinant(basis)
        if not det:
            continue
        d = abs(det)
        nonsingular[d] += 1
        y = []
        for i in range(8):
            replaced = [rows[j][:i]+[fee[j]]+rows[j][i+1:] for j in jj]
            y.append(determinant(replaced)*(1 if det > 0 else -1))
        if not all(dot(y,row) <= d*f for row,f in zip(rows,fee)):
            continue
        admissible[d] += 1
        require(all(dot(y,rows[j]) == d*fee[j] for j in jj), "dual equality")
        if d == 3:
            require(jj == free, ("thirds", jj))
        if d == 2:
            require(sum(fee[j] for j in jj) == 1, ("double basis",jj))
            odd = []
            for k in range(1,9):
                for subset in combinations(jj,k):
                    if all(v%2 == 0 for v in add(subset)):
                        odd.append(subset)
            require(len(odd) == 1 and odd[0] in conversions, ("doubles",jj,odd))
            residues.add(odd[0])
    require(nonsingular == {1:1360,2:20,3:1}, nonsingular)
    require(admissible == {1:61,2:4,3:1}, admissible)
    require(residues == conversions.keys(), "missing double cases")
    print("Six-point support: 14 cycles, 3003 candidate bases, "
          "admissible |det|=1,2,3 counts 61,4,1. All residue identities OK.")


def prices(m):
    h = tuple(range(m))
    x,y = m,m+1
    def lam(i,j):
        d = (j-i)%m
        return d if d == 1 else d-m
    def adjusted(i,j,k):
        d = (j-i)%m
        return d - m*(d == m-1-k)
    def normalize(c):
        j = c.index(min(c))
        return c[j:]+c[:j]
    def replace(changes):
        return normalize(tuple(changes.get(i,i) for i in h))
    candidates = {h}
    for count in [1,2]:
        for spots in combinations(h,count):
            for labels in permutations((x,y),count):
                candidates.add(replace(dict(zip(spots,labels))))
    require(len(candidates) <= 1+2*m+2*comb(m,2), "candidate count")
    exceptional = set()
    for a,b in [(x,y),(y,x)]:
        for i in range(m):
            j = (i+1)%m
            ka,kb = replace({i:a}),replace({j:b})
            r = normalize((a,j,i,b)+tuple((i+k)%m for k in range(2,m)))
            exceptional.add(r)
            require(Counter(arcs(r)+arcs(h)) ==
                    Counter(arcs(ka)+arcs(kb)+arcs((i,j))), ("reverse",m,i))
    require(len(exceptional) == 2*m, "distinct reverse cycles")
    seen = set()
    # Reconstruct all chargeable columns of the weighted formulation.
    weighted = {h}
    for a,b in [(x,y),(y,x)]:
        for i in range(m):
            weighted.add(normalize((a,)+tuple((i+k)%m for k in range(m-1))))
            weighted.add(normalize((a,)+tuple((i+k)%m for k in range(m-2))+(b,)))
            for j in range(m):
                gap=(j-i)%m
                if gap not in (0,1,m-1):
                    joint=replace({i:a,j:b})
                    weighted.add(joint)
                    require(Counter(arcs(joint)+arcs(h)) ==
                            Counter(arcs(replace({i:a}))+arcs(replace({j:b}))),
                            ("joint substitution",m,i,j))
                if not gap:
                    continue
                # Cross the exit ports of two single substitutions (§7).
                def crossed(first,last):
                    return (a,)+tuple((first+1+k)%m for k in range(1+(last-first-2)%m))
                s1,s2=crossed(i,j),crossed(j,i)
                require(m not in (len(s1),len(s2)), "crossed paths must be free")
                require(Counter(arcs(replace({i:a}))+arcs(replace({j:a}))) ==
                        Counter(arcs(s1)+arcs(s2)+
                                (arcs(h) if gap not in (1,m-1) else ())),
                        ("same-port inequality",m,i,j))
    require(weighted == candidates, ("weighted list",m))
    total = 0
    special = {h, replace({0:x}), replace({1:y})}
    support = set(e for c in special for e in arcs(c))
    present = set()
    for c in cycles(m+2):
        total += 1
        e = set(arcs(c))
        if e <= support:
            present.add(c)
        if len(c) == m:
            common = set(c).intersection(h)
            no_chord = all(i not in common or j not in common
                           for i,j in e.symmetric_difference(arcs(h)))
            require(no_chord == (c in candidates), ("substitution",m,c))
        score = sum(lam(i,j) for i,j in e if i < m and j < m)
        ports = [k for k in (x,y) if k in c]
        if not ports:
            require(score <= m*(c == h), ("internal",c))
        elif len(ports) == 1 or (x,y) in e or (y,x) in e:
            if len(c) == 2 and len(ports) == 2:
                continue
            first, = (j for i,j in e if i>=m and j<m)
            last, = (i for i,j in e if i<m and j>=m)
            bound = adjusted(first,last,len(ports))
            require(score <= bound + m*(len(c) == m), ("port",m,c))
        else:
            after = dict(e)
            before = {j:i for i,j in e}
            bound = sum(adjusted(after[a],before[a],1) for a in ports)
            if score > bound + m*(len(c) == m):
                seen.add(c)
            if score>bound and c not in exceptional:
                require(c in weighted, ("positive separated ring",m,c))
    require(present == special, ("reverse penalty indispensable",m,present))
    require(seen == exceptional, ("missing exceptions",m,seen ^ exceptional))
    print(f"n={m+2}: {total} cycles, {len(seen)} reverse exceptions, "
          f"{len(candidates)} weighted orientations and same-port identities: OK.")


if __name__ == "__main__":
    six_points()
    for length in range(3,8):
        prices(length)
