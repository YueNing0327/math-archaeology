"""Upper and lower width certificates, I=[1,2], d=1. Python 3.10+."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod, lcm
from itertools import product, combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_sample_count import M,N,U,T,ERR,PRODUCTS,root,decimal,gram
from verify_correlation import positive_inverse,require

R = 12   # degree R-1 interpolation
SCALE = factorial(R-1)*lcm(*(comb(R-1,j) for j in range(R)))
K = 10**6
D = 10**38
S = 10**14
E = Q(2,D)
require(D*ERR<T and M==128 and N==34)

@lru_cache(None)
def sample(a,b):
    """Position a means 1+a/(128*10^6); the output is scaled by D."""
    if a>b:
        return sample(b,a)
    if a%K==0 and b%K==0:
        return gram(a//K,b//K)*D//T
    p=4*(M*K)**2
    offsets=[(M*K+b)*j for j in range(1,N+1)]
    value=0
    for n,row in enumerate(PRODUCTS,1):
        x=(M*K+a)*n
        value+=sum(w*(p*U//(p+(x-y)**2)) for w,y in zip(row,offsets))
    return value*D//T


def dot(a,b):
    require(len(a)==len(b))
    return sum(u*v for u,v in zip(a,b))


def polynomial(cell):
    """R interpolation controls as integer rows divided by SCALE."""
    rows=[]
    for order in range(R):
        row=[]
        for j in range(R):
            gaps=[cell-h for h in range(R) if h!=j]
            num=sum(prod(d+int(k in ix) for k,d in enumerate(gaps))
                    for ix in combinations(range(R-1),order))
            den=comb(R-1,order)*prod(j-h for h in range(R) if h!=j)
            require(SCALE%den==0)
            row.append(num*(SCALE//den))
        require(sum(row)==SCALE)
        rows.append(row)
    return rows


def subdivide(rows):
    """Integer de Casteljau at one half; both outputs gain a factor 2**(R-1)."""
    left,right=[],[]
    for k in range(R):
        left.append([v*2**(R-1-k) for v in rows[0]])
        right.append([v*2**(R-1-k) for v in rows[-1]])
        rows=[[v+w for v,w in zip(a,b)] for a,b in zip(rows,rows[1:])]
    return left,right[::-1]


def certify(nodes,low,target):
    n=len(nodes)
    G=[[sample(i,j) for j in nodes] for i in nodes]
    inv=positive_inverse([[Q(g,D)-(n*E if i==j else 0)
                          for j,g in enumerate(row)] for i,row in enumerate(G)])
    # Bound the inverse quadratic on the sign cube. For any rank n-1 map
    # some l1-normalized combination of the n nodes has zero image.
    C=max(sum(x*dot(row,s) for x,row in zip(s,inv))
          for s in product((-1,1),repeat=n))
    lower=1/root(C)
    require(lower>low)

    # v(nodes[j])+v(nodes[j+1]) span the comparison space.
    V=[[G[i][j]+G[i][j+1]+G[i+1][j]+G[i+1][j+1]
        for j in range(n-1)] for i in range(n-1)]
    inv=positive_inverse([[Q(x) for x in row] for row in V])
    coeff,gt=[],[]
    for j in range(M+1):
        g=[sample(j*K,a) for a in nodes]
        d=[x+y for x,y in zip(g,g[1:])]
        b=[(S*dot(row,d))//1 for row in inv]
        coeff.append(b)
        gt.append(d)
    norms=[S+2*sum(map(abs,b)) for b in coeff]
    vg=[[dot(row,b) for row in V] for b in coeff]
    inner={}
    for i in range(M+1):
        for j in range(max(0,i-R+1),min(i+R,M+1)):
            inner[i,j]=S*S*sample(i*K,j*K)-S*(dot(coeff[i],gt[j])+dot(coeff[j],gt[i]))+dot(coeff[i],vg[j])

    require(R==12)
    rest=4213597*Q(272,100)*root(Q(comb(2*R,R),4**R))*factorial(R-1)/(4*M**R)
    print('interpolation remainder <=',decimal(rest,True))
    require(rest<target)
    limit=(target-rest)**2
    def check(rows,den,ini,depth):
        for row in rows:
            vals=[dot(row,[inner[ini+i,ini+j] for j in range(R)]) for i in range(R)]
            size=dot([abs(x) for x in row],norms[ini:ini+R])
            if Q(dot(row,vals)+2*size**2, D*(den*S)**2)>limit:
                require(depth<20)
                return max(check(half,den*2**(R-1),ini,depth+1)
                           for half in subdivide(rows))
        return depth

    rows=[polynomial(k) for k in range(R-1)]
    deepest=0
    for k in range(M):
        ini=min(max(0,k-R//2+1),M-R+1)
        deepest=max(deepest,check(rows[k-ini],SCALE,ini,0))
    print('q =',n-1,'nodes:',nodes)
    print('width lower >',decimal(lower),' upper <=',decimal(target,True),
          'max depth =',deepest)
    return target


def main():
    w6=certify([0,14383075,39170337,64853878,91009397,115575622,128000000],
               Q(2838567800,10**12),Q(2838567804,10**12))
    w7=certify([0,11049800,31125838,52743425,75149707,97697497,118121430,128000000],
               Q(1268626278,10**12),Q(1268626282,10**12))
    tol=Q(1,1000)
    threshold=(w6*w6-tol*tol)/(2*tol)
    print('Uniform seven-point bound <= 0.001 for B >=',decimal(threshold,True))
    require(w7<w6 and threshold<Q(353,10**5))


if __name__=='__main__':
    main()
