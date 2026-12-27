"""Finite rational checks for star.md, Python 3.9+, standard library only.

Vertices 0,...,m-1 form H; external vertex k=m. These checks supplement,
but do not replace, the analytic argument for arbitrary sizes and weights.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def cycle(seq):
    seq=tuple(seq)
    require(len(seq)>=2 and len(set(seq))==len(seq), ("not simple",seq))
    return Counter(zip(seq,seq[1:]+seq[:1]))

def add(table, comp, weight):
    require(weight>=0, "negative weight")
    for edge,value in comp.items():
        table[edge]+=value*weight

def leaves(m, i):
    return cycle(m if j==i else j for j in range(m))

def unit(m, active):
    q=Counter()
    for i in active:
        q.update(leaves(m,i))
    return q

def swap(m, active):
    """Return one H and the short cycles, checking all edges of (3)."""
    seq=sorted(active)
    require(len(seq)>=2, "swap needs two leaves")
    out=cycle(range(m))
    for t,i in enumerate(seq):
        j=seq[t-1]
        g=(i-j)%m
        require(2<=g<=m-2, "spacing")
        nodes=(m,)+tuple((i+v)%m for v in range(1,m-g))
        require(2<=len(nodes)<=m-2, "short length")
        out.update(cycle(nodes))
    require(out==unit(m,seq), ("rewiring",m,active))
    return out

def score(q, order, k):
    """Both linear forms L and J of transport.md."""
    L=q[order[-1],order[0]]
    L-=sum(q[a,b] for i,a in enumerate(order) for b in order[i+2:])
    L-=sum(q[k,b] for b in order[1:])
    return L, L+q[order[-2],k]-q[k,order[-1]]

def check_weighted(m, weights, eps):
    M=(m+1)*(m-2)//2
    delta=M*eps
    total=sum(weights.values())
    A=max(weights.values())
    T=min(max(F(0),A-delta),total-A)
    H=cycle(range(m))
    J=Counter(permutations(range(m+1),2))
    q=Counter()
    for i,a in weights.items():
        add(q, leaves(m,i),a)
    add(q,J,eps)
    for i,a in weights.items():
        order=tuple((i+t)%m for t in range(1,m+1))
        require(score(q,order,m)[1]==a-delta, "pair bound")
        require(score(q,order[:-1]+(m,),i)[0]==2*a-total-delta, "single bound")
    breaks={F(),T}
    breaks.update(a-delta for a in weights.values() if 0<=a-delta<=T)
    knots=sorted(breaks)
    breaks.update((a+b)/2 for a,b in zip(knots,knots[1:]))
    for h in sorted(breaks):
        out=Counter()
        c={i:min(h,a) for i,a in weights.items()}
        if h:
            endpoints={F(),h}
            intervals={}
            offset=F()
            for i,length in c.items():
                intervals[i]=(offset%h,length)
                endpoints.update([offset%h,(offset+length)%h])
                offset+=length
            spent=Counter()
            center=F()
            geo=sorted(endpoints)
            for left,right in zip(geo,geo[1:]):
                midpoint=(left+right)/2
                active={i for i,(start,length) in intervals.items()
                        if (midpoint-start)%h<length}
                require(len(active)>=2, "insufficient cover")
                add(out,swap(m,active),right-left)
                for i in active:
                    spent[i]+=right-left
                center+=right-left
            require(center==h and all(spent[i]==c[i] for i in c), "wrap")
        b={i:a-c[i] for i,a in weights.items()}
        levels=sorted({F(0),delta}|{a for a in b.values() if 0<a<delta})
        for lo,hi in zip(levels,levels[1:]):
            active={i for i,t in b.items() if t>lo}
            layer=unit(m,active)
            add(layer,J,F(1,M))
            add(out,layer,hi-lo)
        for i,a in weights.items():
            left=max(0,b[i]-delta)
            require(left==max(0,a-delta-h),"residual weight")
            add(out,leaves(m,i),left)
        require(out==q, ("weighted recomposition",m,h))
    return len(breaks)

def main():
    cases=0
    scores=0
    for m in range(4,13):
        for r in range(2,m//2+1):
            for active in combinations(range(m),r):
                if min((i-active[t-1])%m for t,i in enumerate(active))<2:
                    continue
                swap(m,active)
                cases+=1
        if m<=6:
            J=Counter(permutations(range(m+1),2))
            M=(m+1)*(m-2)//2
            # Every nonadjacent active set is a substar; the largest
            # possible L or J before adding the uniform floor is <=1.
            sets=[active for r in range(m//2+1)
                  for active in combinations(range(m),r)
                  if all((i+1)%m not in active for i in active)]
            for v in permutations(range(m+1)):
                order,k=v[:-1],v[-1]
                require(score(J,order,k)==(-M,-M),"floor shift")
                vals=[score(leaves(m,i),order,k) for i in range(m)]
                for active in sets:
                    for f in [0,1]:
                        require(sum(vals[i][f] for i in active)<=1,"unit layer")
                        scores+=1
    print("PASS:",cases,"unit rewiring checks;",scores,"unit substar scores with uniform shift")
    count=0
    for m in range(4,15):
        indices=list(range(0,m-1,2))
        M=(m+1)*(m-2)//2
        for weights in [
            {i:F(1) for i in indices},
            {i:F(k,3) for k,i in enumerate(indices)},
            {i:F(17,3) if i==0 else F(i+1,14) for i in indices},
            {i:F(i+1,2+i%3) for i in indices},
        ]:
            for delta in map(F,('0','1/5','1/2','1','8')):
                count+=check_weighted(m,weights,delta/M)
    print("PASS:",count,"weighted frontier knots and intermediate points")
    for n in (5,7,11,15):
        r=(n-1)//2
        M=n*(n-3)//2
        print(f"n={n}, epsilon=1/{2*M}, minimum=1/2, protecting center={F(r,2)}, ratio={r}")

if __name__=='__main__':
    main()
