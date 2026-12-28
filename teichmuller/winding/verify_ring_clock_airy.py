"""Exact restricted Airy ranks; signed Newton certificates and finite cut checks."""
from functools import lru_cache
from math import comb
from verify_ring_edge_depth_finite import Transfer,require
from verify_ring_order_geometry import integer_basis

@lru_cache(None)
def transfer(k):
    return Transfer(k)

@lru_cache(None)
def rising(t,k):
    v=[1]
    for i in range(1,k+1):
        m,r=divmod(v[-1]*(12*t+8*(i-1)),i)
        require(not r,"binomial")
        v.append(m)
    return v

@lru_cache(None)
def column(h,k,j):
    # V^h z^j, z=-2p/V; transition scaled by 16^k.
    v=[0]*(j+k)
    rise=rising(h-j,k)
    for d in range(min(j,k)+1):
        g=transfer(k).powers[d]
        for i in range(max(d,1),k+1):
            l=j-d+k-i
            term = sum(g[u]*rise[i-u] for u in range(d,i+1))
            v[l]+=term*comb(j,d)*comb(k-1,i-1)*(-8)**(k-i)*(-1)**abs(j-l)*2**(k+j-l)
    return tuple(v)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

@lru_cache(None)
def words(p,largest):
    if not p:return ((),)
    return tuple(w+(k,) for k in range(2,min(p,largest)+1) for w in words(p-k,largest))

def table(h,p,select):
    @lru_cache(None)
    def ev(word):
        if not word:return (1,)*(2*p+1)
        k=word[-1]
        previous=ev(word[:-1])
        u=p-sum(word)
        return tuple(dot(previous,column(h+u,k,j)) for j in range(p+1+u))
    res=[ev(w) for w in select]
    ev.cache_clear()
    return res

def det(rows):
    a=[list(row) for row in rows]
    n=len(a)
    sign=1
    prev=1
    for j in range(n-1):
        if not a[j][j]:
            i=next((i for i in range(j+1,n) if a[i][j]),None)
            if i is None:return 0
            a[j],a[i]=a[i],a[j]
            sign=-sign
        pivot=a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k]=(a[i][k]*pivot-a[i][j]*a[j][k])//prev
        prev=pivot
    return a[-1][-1]*sign

def differences(values):
    out=[]
    while values:
        out.append(values[0])
        values=[y-x for x,y in zip(values,values[1:])]
    return out

def induction(h):
    return [[sum(x*comb(l,i) for l,x in enumerate(column(h,k,j))) for j in range(6)]
            for k,m in [(2,4),(3,2)] for i in range(m)]

def seeds(n):
    return [column(n-3,2,0)+(0,),column(n-3,2,1),column(n-4,3,0)]

def prefixes():
    # For every minor, check h=1,...,64 then the whole half-line h>=65
    # by the Newton forward differences of the determinant polynomial.
    for largest, first in [(3,13),(9,7)]:
        for p in range(2,first+3):
            ws=words(p,largest)
            use=list(range(min(len(ws),p+1)))
            if p==15:
                use[-2:]=[16,17]
            r=len(use)
            degree=r*p-r*(r-1)//2
            select=[ws[i] for i in use]
            values=[det([row[:r] for row in table(h,p,select)])
                    for h in range(1,degree+2)]
            a=differences(values)
            for h in range(1,65):
                require(a[0]!=0,("prefix root",largest,p,h))
                a=[x+y for x,y in zip(a,a[1:]+[0])]
            require(a[0]!=0 and all(x*a[0]>=0 for x in a),("tail",largest,p))
            require(r==p+1 if p>=first else r==len(ws), ("row count",p,r))
        print("PASS: all uniform prefix minors; largest allowed entry",largest)
    # Sizes 6 and 3, elementary row degree bounds 14 and 7 respectively.
    a=differences([det(induction(h)) for h in range(1,16)])
    b=differences([det(seeds(n)) for n in range(7,15)])
    require(a==[78275778969600*x for x in [6527,30017,45090,21600]+[0]*11],"prefix induction")
    require(b==[-9437184*x for x in [3360,7690,10060,7629,3132,540]+[0]*2],"suffix induction")
    print("PASS: both uniform induction minors.")


def counts(limit,largest):
    c=[1,0]
    for p in range(2,limit+1):
        c.append(sum(c[p-k] for k in range(2,min(largest,p)+1)))
    return c


def predicted(p,n,largest,c):
    bound=max(1,2*n//3-1 if largest==3 else n-2)
    return min(p+1,c[p],c[n],bound)


def grid(limitp,limitn,largest):
    # The actual unshifted Airy transfer uses p=b-V/4 and V, unlike the
    # differential-operator proof which uses projective coordinates.
    c=counts(limitp+limitn,largest)
    base=Transfer(limitp+limitn)
    suffix=[[],[]]
    for n in range(2,limitn+1):
        rows=[base.source(0,n)] if n<=largest else []
        rows.extend(base.backward(0,n-k,k,v) for k in range(2,min(n,largest)+1) for v in suffix[n-k])
        suffix.append(integer_basis(rows))
        expect=min(c[n],max(1,2*n//3-1 if largest==3 else n-2))
        require(len(suffix[n])==expect, ("suffix",largest,n))
    for p in range(limitp+1):
        ws=words(p,largest)
        for n in range(2,limitn+1):
            values=table_dot(n,p,base,suffix[n],ws)
            rank=len(integer_basis(values))
            expected=predicted(p,n,largest,c)
            require(rank==expected,("small cut",n,p,rank,expected))
    print("PASS: all small cuts for",largest,"p <=",limitp,"n <=",limitn)
def table_dot(n,p,t,suffix,ws):
    rows=[]
    initial=Transfer(n+p).initial()
    for w in ws:
        v=initial
        rem=p+n
        for k in w:
            rem-=k
            v=t.forward(0,rem,k,v)
        rows.append([dot(v,col) for col in suffix])
    return rows

def peaks(largest):
    c=counts(100,largest)
    vals=[max(predicted(p,w-p,largest,c) for p in range(w-1)) for w in range(2,101)]
    target=[(2*w-1)//5 if largest==3 else (w-1)//2 for w in range(2,101)]
    require(max(w for w in range(2,101) if vals[w-2]!=target[w-2])==(33 if largest==3 else 15),
            ("last peak exception",largest))
    print("PASS: Airy peaks 2..36",largest,vals[:35])


def clock_check(largest):
    # Canonical clock evaluated at z=2, rows scaled to clear negative exponents.
    # Keep one prefix per length (discarded rows are scalar multiples).
    def score(w,q):
        return sum((2**(i%q))*(k-2-4*int(i<len(w)-1)) for i,k in enumerate(w))
    for p in range(2,11):
        for n in range(2,11):
            q=max(1,(p+n-1)//2)
            lengths={}
            for w in words(p,largest):
                lengths[len(w)]=w
            cols=words(n,largest)
            expected=min(len(lengths),len({score(w,n) for w in cols}))
            if largest==3:
                require(expected==min(len(lengths),len(cols)),"Hoffman distinct exponents")
            rows=[]
            for w in lengths.values():
                exponents=[score(w+v,q) for v in cols]
                low=min(exponents)
                rows.append([2**(a-low) for a in exponents])
            require(len(integer_basis(rows))==expected,("clock rank",largest,p,n))
    print("PASS: clock comparison for",largest,"all p,n=2,...,10.")


if __name__=="__main__":
    prefixes()
    grid(12,21,3)
    grid(6,10,100)
    for maximum in (3,100):
        peaks(maximum)
        clock_check(maximum)
