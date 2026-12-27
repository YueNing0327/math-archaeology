"""Independent checks and sparse encoder for trace-stability.md (standard library)."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import cos, sin, pi, sqrt
from collections import defaultdict


def orthogonal_rows(n):
    """First row constant; use Sylvester when possible, DCT-II otherwise."""
    if n & (n-1) == 0:
        for k in range(n):
            yield [(-1)**((j & k).bit_count()) / sqrt(n) for j in range(n)]
    else:
        yield [1/sqrt(n)]*n
        for k in range(1, n):
            yield [sqrt(2/n)*cos(pi*(j+0.5)*k/n) for j in range(n)]


def round_robin(vertices):
    """Partition pairs into near-perfect matchings; None denotes the bye."""
    if len(vertices) <= 1:
        return
    wheel = list(vertices)
    if len(wheel) % 2:
        wheel.append(None)
    for _ in range(len(wheel)-1):
        pairs = zip(wheel[:len(wheel)//2], reversed(wheel))
        yield [tuple(sorted((i, j))) for i, j in pairs if i is not None and j is not None]
        wheel = [wheel[0], wheel[-1], *wheel[1:-1]]


def matching_vectors(edges):
    for row in orthogonal_rows(len(edges)):
        yield {pair: x/sqrt(2) for pair, x in zip(edges, row, strict=True) if abs(x) > 1e-14}


def construct(m, r):
    """Return the block partition and a Frobenius ON family (upper triangle only)."""
    h = m*(m+1)//2-r
    if not (m >= 2 and 1 <= r and h >= 1):
        raise ValueError("require m>=2 and 1<=r<m*(m+1)/2")
    if h >= m:
        edges = list(combinations(range(m), 2))[:r]
        return [[i] for i in range(m)], [{edge: 1/sqrt(2)} for edge in edges]
    groups = [list(range(j, m, h)) for j in range(h)]
    H = []
    for group in groups:
        for row in list(orthogonal_rows(len(group)))[1:]:
            H.append({(i,i): x for i,x in zip(group,row) if abs(x) > 1e-14})
        for matching in round_robin(group):
            H.extend(matching_vectors(matching))
    for a, b in combinations(groups, 2):
        if len(a) > len(b):
            a, b = b, a
        for offset in range(len(b)):
            edges = [tuple(sorted((i, b[(j+offset) % len(b)]))) for j,i in enumerate(a)]
            H.extend(matching_vectors(edges))
    assert len(H) == r
    return groups, H


def frobenius(H, K):
    return sum((1 if i == j else 2)*v*K.get((i,j),0.0) for (i,j),v in H.items())


def check_design(m, r, groups, matrices):
    """Compute the exact-in-theory support maximum for this construction.
    Also exhibit a vector giving that maximum. Trig operations are floating point.
    """
    h = m*(m+1)//2-r
    group_of = {i:j for j,g in enumerate(groups) for i in g}
    worst = 0.0
    highest_rank = 0
    seen = defaultdict(list)
    for H in matrices:
        assert abs(frobenius(H,H)-1) < 1e-11
        assert all(abs(sum(H.get((i,i),0) for i in group)) < 1e-11 for group in groups)
        for key in H:
            for previous in seen[key]:
                assert abs(frobenius(previous,H)) < 1e-11
            seen[key].append(H)
        vertices = [u for i,j in H for u in ([i] if i == j else [i,j])]
        assert len(set(vertices)) == len(vertices)
        highest_rank = max(highest_rank, len(vertices))
        i,j = max(H, key=lambda k:abs(H[k]))
        a,b = group_of[i],group_of[j]
        assert all({group_of[u],group_of[v]} == {a,b} for u,v in H)
        norm = abs(H[i,j])
        x = [0.0]*m
        if a == b:
            size = len(groups[a])
            bound = size*norm
            if i == j:
                assert bound <= sqrt(2*size)+1e-11
            else:
                assert bound <= size/sqrt(size//2)+1e-11
            x[i] = sqrt(len(groups[a])/(1 if i == j else 2))
            x[j] = x[i]
        else:
            bound = 2*sqrt(len(groups[a])*len(groups[b]))*norm
            assert bound <= 2*sqrt(max(len(groups[a]),len(groups[b])))+1e-11
            x[i],x[j] = sqrt(len(groups[a])),sqrt(len(groups[b]))
        for u, group in enumerate(groups):
            if u not in (a,b):
                x[group[0]] = sqrt(len(group))
        assert all(abs(sum(x[i]**2 for i in group)-len(group)) < 1e-10 for group in groups)
        # For h>m only these two entries are used: choose I+Eij+Eji as the PSD witness.
        if h>m:
            assert len(H)==1 and i!=j
            value = 2*H[i,j]
        else:
            value = sum((1 if u==v else 2)*x[u]*x[v]*z for (u,v),z in H.items())
        assert abs(abs(value)-bound) < 1e-10
        worst = max(worst,bound)
    kappa = 1/worst
    upper = min(1/sqrt(2), sqrt(h*((m+1)/2-1/m)/r))
    if m%2 and h==1:
        upper = min(upper,sqrt(m-1)/m)
    lower = 1/sqrt(2) if h>=m else 1/(2*sqrt((m+h-1)//h))
    assert lower-1e-10 <= kappa <= upper+1e-10
    if h==1 and (m & (m-1))==0:
        assert abs(kappa-1/sqrt(m)) < 1e-10
    assert highest_rank <= 2*((m+len(groups)-1)//len(groups))
    return kappa, upper, highest_rank


def check_overlap():
    """Exact non-coordinate examples, including both types, overlap >1, and t>2/3.
    The fifth basis vector has squared length 2 to keep coefficients rational.
    """
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))+u[-1]*v[-1]

    for j in range(1,129):
        a=Q(j,128)
        p,q=2*a/(1+2*a*a),(1-2*a*a)/(1+2*a*a)
        planes=[((1,0,0,0,0),(0,1,0,0,0)),
                ((p,p,q,0,0),(p,-p,0,q,0)),
                ((q/2,q/2,0,p,Q(1,2)),(q/2,q/2,0,p,Q(-1,2)))]
        assert all(dot(u,u)==dot(v,v)==1 and not dot(u,v) for u,v in planes)
        for i,P in enumerate(planes):
            t=Q(0)
            first=[]
            second=[]
            for k,R in enumerate(planes):
                if i==k:
                    continue
                a,b,c,d=[dot(x,y) for x in P for y in R]
                assert a*a==b*b==c*c==d*d
                g=4*a*a
                determinant=a*d-b*c
                # K_i against H_k and P_k: bessel contribution and squared overlap.
                if determinant:
                    assert (a*c-b*d)**2==g*g/4 and a*c+b*d==0
                    t+=(a*c-b*d)**2
                    second.append(g)
                else:
                    assert a*c-b*d==0 and (a*c+b*d)**2==g*g/4
                    first.append(g)
            assert all(h*h/2 <= (1-t)*(2-h*h/2) for h in first)
            cross=5-1+t-(2+sum(first)+sum(second))/2
            assert all(cross>=g/(2+g) for g in second)
            if j==64 and i==0:
                assert t>Q(2,3) and max(second)>1 and first


def check_proofs():
    # The third row of the three-edge cosine table attains the seven-vertex bound.
    matching = next(round_robin(list(range(7))))
    mixed = list(matching_vectors(matching))[2]
    actual = 7*abs(mixed[matching[1]])
    assert abs(actual-7/sqrt(3)) < 1e-11 and actual > 7/sqrt(6)
    # Upper-envelope arithmetic for the sharp capacity proof.
    # h(t)^2=4(1-t)/(2-t); its second derivative sign follows from the formula in the note.
    for t in [Q(2,3),Q(1)]:
        assert Q(28,9)*(Q(7,4)-Q(9,8)*t) <= 6-4*t
    for m in range(3,501):
        r=m*(m-1)//2+1
        assert Q(4*r*(m+2),m*m) == 2*m+2+Q(8,m*m)
        assert Q(4*r*(m-2),m*m)+Q(16*r,m*m) > 2*m+2
    # The exact 3x3 orbit: tau = cos(2 delta) = 2/(3 sqrt(6)).
    assert -4 + 6*Q(2,3) == 0
    assert 6+12+12 == 30
    def det(A):
        return sum(A[0][j]*(A[1][(j+1)%3]*A[2][(j+2)%3]-
                            A[1][(j+2)%3]*A[2][(j+1)%3]) for j in range(3))
    c=sqrt((1+2/(3*sqrt(6)))/2)
    d=sqrt(1-c*c)
    orbit=[]
    for j in range(5):
        a=2*pi*j/5
        y=sqrt(6)*cos(2*a)
        z=sqrt(6)*sin(2*a)
        u=sqrt(6)*(c*cos(a)-d*sin(a))
        v=sqrt(6)*(d*cos(a)+c*sin(a))
        A=[[-1+y,z,u],[z,-1-y,v],[u,v,2]]
        assert abs(det(A)) < 1e-11
        H={(i,k):A[i][k]/sqrt(30) for i in range(3) for k in range(i,3)}
        assert abs(frobenius(H,H)-1)<1e-11
        assert all(abs(frobenius(H,K)) < 1e-11 for K in orbit)
        orbit.append(H)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", nargs="*", type=int, help="matrix size m and channels r")
    parser.add_argument("--show",action="store_true",help="list upper triangles, indices from 1")
    args=parser.parse_args()
    if not __debug__:
        parser.error("Do not use -O.")
    if args.shape:
        if len(args.shape)!=2:
            parser.error("supply m r")
        m,r=args.shape
        groups,H=construct(m,r)
        k,up,rank=check_design(m,r,groups,H)
        print(f"m={m}, channels={r}, blocks={list(map(len,groups))}, max rank={rank}")
        print(f"kappa_inf={k:.10f}; general upper={up:.10f}")
        if args.show:
            for i,row in enumerate(H,1):
                print(f"H{i}:", " ".join(f"({u+1},{v+1}):{value:.8g}" for (u,v),value in row.items()))
        return
    check_proofs()
    check_overlap()
    count=0
    for m in range(2,19):
        for h in range(1,m+1):
            r=m*(m+1)//2-h
            check_design(m,r,*construct(m,r))
            count+=1
        check_design(m,m-1,*construct(m,m-1))
        count+=1
    print("PASS:",count,"sparse designs; 3x3 orbit; 128 rational plane triples; capacity arithmetic.")


if __name__ == "__main__":
    main()
