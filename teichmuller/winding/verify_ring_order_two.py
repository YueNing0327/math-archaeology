"""Ordered double endpoints: certificate by lifting the two adjacent transfers."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, prod

from verify_ring_bridge_poles import elementary, response, polynomial, require, mul, comm, zeros

def addscaled(a, b, scale=1):
    return tuple(tuple(x+scale*y for x,y in zip(r,s)) for r,s in zip(a,b))


def ident(n):
    return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))


def residue_matrices(c, d, t, u, v):
    return [((a,x,z),(0,b,y),(0,0,0)) for a,b,x,y,z in zip(c,d,t,u,v)]


def local_transfer(weight, poles, residues, words=None):
    def moment(j):
        out=zeros(3)
        for a,r in zip(poles,residues):
            out=addscaled(out,r,a**j)
        return out
    atoms=[moment(j) for j in range(weight)]
    def product(indices):
        result=ident(3)
        for j in indices:
            result=mul(result,atoms[j])
        return result
    source = elementary(weight) if words is None else words
    parts=[(b,coef,product(b[1:]),product(b[:-1])) for b,coef in source]
    def pq(x):
        p=q=zeros(3)
        for b,coef,a,h in parts:
            p=addscaled(p,a,coef*x**b[0])
            q=addscaled(q,h,coef*x**b[-1])
        return p,q
    flow=[]
    for x,h in zip(poles,residues):
        p,q=pq(x)
        flow.append(addscaled(mul(h,p),mul(q,h),-1))
    for i in range(3):
        for j in range(3):
            require(not sum(m[i][j] for m in flow),"preserved residue sum")
            if i>=j:
                require(not any(m[i][j] for m in flow),"fixed diagonal")
    return pq(0)[0],flow


def lifted(weight,poles,c,d,words=None):
    n=len(poles)-1
    size=(n+1)**2
    # Coordinates: 1, u, v, t tensor u. Last residue is minus the sum.
    def sample(i=None,j=None,k=None):
        # Evaluate the operator on the column [Y_13+Y_23]. The linear u
        # contribution from Y_23 is subtracted when extracting t tensor u.
        def vector(index):
            a=[int(index==h) for h in range(n)]
            return a+[-sum(a)]
        t,u,v=map(vector,(i,j,k))
        p,flow=local_transfer(weight,poles,residue_matrices(c,d,t,u,v),words)
        col=[p[0][2]+p[1][2]]
        col.extend(h[1][2]+p[1][1]*b+p[0][1]*b for h,b in zip(flow[:-1],u))
        col.extend(h[0][2]+p[0][0]*b for h,b in zip(flow[:-1],v))
        col.extend(flow[a][0][1]*u[b]+t[a]*flow[b][1][2]+p[0][0]*t[a]*u[b]
                   for a in range(n) for b in range(n))
        return col
    pairs=[(i,j) for i in range(n) for j in range(n)]
    out=[[0]*size]
    uc=[sample(j=j) for j in range(n)]
    out.extend(uc)
    out.extend(sample(k=i) for i in range(n))
    for i,j in pairs:
        out.append([x-y for x,y in zip(sample(i,j),uc[j])])
    return tuple(zip(*out))


def conditions():
    fac=set()
    def add(*terms):
        u=tuple(sum(w[i] for w in terms) for i in range(3))
        g=gcd(*u)
        if next(a for a in u if a)<0:g=-g
        fac.add(tuple(a//g for a in u))
    for order in ((0,1,2),(0,2,1)):
        points=[tuple(int(i in order[:j]) for i in range(3)) for j in range(4)]
        for x,y in combinations(points,2):
            add(x,[-t for t in y])
            for z in points:
                if z not in (x,y):
                    add(x,y,[-2*t for t in z])
            add(x,y,*[[-t for t in z] for z in points if z not in (x,y)])
    return sorted(fac)

def expand(factors):
    terms={(0,0,0):1}
    for f in factors:
        t={}
        for k,a in terms.items():
            for j,b in enumerate(f):
                if b:
                    new=k[:j]+(k[j]+1,)+k[j+1:]
                    t[new]=t.get(new,0)+a*b
        terms={k:a for k,a in t.items() if a}
    return terms


def reduced(data,mod):
    return tuple(tuple(a.numerator*pow(a.denominator,-1,mod)%mod for a in row)
                 for row in data)


def modcomm(a,b,mod):
    return tuple(tuple(x%mod for x in row) for row in comm(a,b))


def evaluate(e,f,mod,terms,positions,others=()):
    a=modcomm(e,f,mod)
    @lru_cache(None)
    def ad(i,r):
        return modcomm(a,ad(i,r-1),mod) if r else ((e,f)+others)[i]
    @lru_cache(None)
    def inner(j,k,y,z):
        return modcomm(ad(j,y),ad(k,z),mod)
    def combine(i,j,k):
        h=zeros(len(e))
        for (x,y,z),value in terms.items():
            h=addscaled(h,modcomm(ad(i,x),inner(j,k,y,z),mod),value)
        return reduced(h,mod)
    return {idx:combine(*idx) for idx in positions}


def numeric(poles,a,b):
    den=[prod(i-j for j in poles if i!=j) for i in poles]
    t=[Q(1,x) for x in den]
    c=[q*prod(p+x for x in a) for q,p in zip(t,poles)]
    d=[q*prod(p+x for x in b) for q,p in zip(t,poles)]
    v=[0]*(2*len(poles)-1)+[x*y for x in t[:-1] for y in t[:-1]]
    matrices=[lifted(w,poles,c,d) for w in (3,5,7)]
    # Check all entries, not just the final readout, against the raw cut table.
    from verify_ring_edge_depth_finite import lifted as table
    from verify_ring_bridge_poles import bracket
    raw=bracket(table(3),table(5),3,5)
    words=tuple((tuple(map(len,format(i,"08b").split("1"))), Q(coeff,18))
                for i,coeff in enumerate(raw) if coeff)
    require(lifted(8,poles,c,d,words)==comm(*matrices[:2]), "all entries of weight eight")
    return matrices,v


def mr(x,mod):
    return x.numerator*pow(x.denominator,-1,mod)%mod


def direct_test(transfer,v,first,second):
    from verify_ring_edge_depth_finite import lifted as table
    from verify_ring_bridge_poles import expand as series, bracket
    bot=polynomial((-1,-2,-3))
    r,s=[series(polynomial(off),bot,16) for off in (first,second)]
    t=series([0,0,0,1],bot,16)
    def raw(arr):
        total=0
        for index in range(len(arr)//2,len(arr),2):
            if not arr[index]:
                continue
            word=[len(b)+1 for b in format(index,"b").split("1")[1:]]
            # First transition is placed at position j, second at the last letter.
            for j in range(len(word)-1):
                total+=arr[index]*t[word[j]]*t[word[-1]]*prod(r[k] for k in word[:j])*prod(s[k] for k in word[j+1:-1])
        return total
    e,f,g=transfer
    a=comm(e,f)
    A=bracket(table(3),table(5),3,5)
    for w,x,bits,scale in [
            (7,g,table(7),16),(8,a,A,18),
            (10,comm(e,g),bracket(table(3),table(7),3,7),16),
            (11,comm(a,e),bracket(A,table(3),8,3),18),
            (13,comm(a,f),bracket(A,table(5),8,5),18**2)]:
        actual=raw(bits)
        expect=scale*sum(a*b for a,b in zip(x[0],v))
        require(actual==expect,("words",w,actual,expect))
    print("PASS: direct strict-word check through weight 13 for",first,second)


def sequence(data,p,pos):
    hs,v0=data
    e,f,g=[reduced(mat,p) for mat in hs]
    v=[mr(a,p) for a in v0]
    out={}
    for k,h in evaluate(e,f,p,expand(conditions()),pos,(g,)).items():
        vals=[]
        for r in range(p):
            if r==1:base=h
            vals.append(sum(x*y for x,y in zip(h[0],v))%p)
            h=modcomm(h,e,p)
        require(h==base,("matrix period",k))
        out[k]=vals
    return out


def verify_single():
    from itertools import product
    fac=conditions()
    require(len(fac)==25 and len(expand(fac))==216,"polynomial")
    # Enumerate the five symbolic eigenvalues as pairs of coefficients of a,b.
    spectrum=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
    for path in product(spectrum,repeat=4):
        for order in [(0,1,2),(0,2,1),(1,2,0),(2,1,0)]:
            increments=[None]*3
            for i,j in enumerate(order):
                increments[j]=tuple(a-b for a,b in zip(path[i],path[i+1]))
            require(any(all(sum(c*v[k] for c,v in zip(row,increments))==0 for k in (0,1))
                        for row in fac),("spectral cover",path,order))
    for m in (3,4,7,9):
        bot=polynomial([-i for i in range(1,m+1)])
        e,f=[reduced(response([1],bot,w),61) for w in (3,5)]
        out=evaluate(e,f,61,expand(fac),[(0,0,1),(0,1,1)])
        require(all(a==zeros(m) for a in out.values()),("sample single",m))
    print("PASS: 25 factors, 216 terms, all 2500 symbolic paths, four single endpoint checks.")


def main():
    verify_single()
    p=61
    a,b=(0,0,0),(0,1,1)
    first=numeric((1,2,3),a,b)
    second=numeric((1,2,3),b,a)
    direct_test(*first,a,b)
    direct_test(*second,b,a)
    pos=[(0,0,1),(0,0,2),(0,1,1),(0,1,2),(1,0,2),(1,1,2),(0,2,2)]
    left,right=[sequence(data,p,pos) for data in (first,second)]
    s=pos[0]
    require((left[s][0],right[s][0])==(41,52),"weight 211")
    require((prod(left[s][1:])%p,prod(right[s][1:])%p)==(16,3),"211 chain")
    print("PASS: weight 211 and each separate chain, modulo 61.")
    for i,(x,y,initial,period) in enumerate([
        (pos[1],pos[2],41,48),(pos[3],pos[4],30,23),(pos[5],pos[6],46,42)]):
        delta=[(a*d-b*c)%p for a,b,c,d in zip(left[x],left[y],right[x],right[y])]
        require(delta[0]==initial and prod(delta[1:])%p==period,("determinant",i))
        print("PASS: weight",213+2*i,"initial and product for the next 60:",initial,period)


if __name__=="__main__":
    main()
