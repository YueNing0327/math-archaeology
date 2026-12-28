"""Exact mod-3 certificate for ring-tooth-flow.md. Standard library."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from verify_ring_edge_depth_finite import extend, readings, require, small_bracket
from verify_ring_slope_more import check_universal, polynomials

# Weight 8: H acts on p, V, R, Y. Here 4^i = 1.
N=8
H=[[0]*(N+1) for _ in range(4)]
for j in range(1,N+1):
    h=comb(2*j,j)
    for i,c in enumerate([-j*comb(2*j+2,j+1),(2*j+1)*h,j+1,j-1 if j>=2 else 0]):H[i][j]=c%3
H[1][0]=H[2][0]=1


def prod(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1))%3 for j in range(N+1)]


@lru_cache(None)
def kernels(a,b,c):
    if a:return prod(H[0],kernels(a-1,b,c))
    if b:return prod(H[1],kernels(a,b-1,c))
    if c:return H[2]
    return [1]+[0]*N


def apply(word,i):
    k=word[-1];poly=[H[i][k-l]*(-1)**l*comb(k-1,l)%3 for l in range(k)];r=k
    for k in word[-2::-1]:
        out=[0]*(r+k)
        for l,j in enumerate(poly):
            if not j:continue
            for a in range(min(l,k)+1):
                R=kernels(a,r+(i<2)-l,int(i>=2))
                for b in range(max(1,a),k+1):
                        out[l-a+k-b]+=j*R[b]*comb(l,a)*comb(k-1,b-1)*(-1)**(k-b)
        poly=[x%3 for x in out];r+=k
    return poly



def check_seed():
    raw=small_bracket(5,3)
    require(all(v%9==0 for v in raw), "integrality")
    cuts=[v//9 for v in raw]
    polys=polynomials(8,cuts)
    check_universal(8,*polys)
    expected=[
        [[1,0,0,2],[],[0,0,2,2,2],[2,0,1,0,1,1]],
        [[0,0,0,2],[],[0,0,2,2,2],[1,2,1,2,0,1]]]
    for side,target in zip(polys,expected):
        for i,x in enumerate(target):
            res=[0]*8
            for word,c in side[0].items():
                if c%3:
                    require(max(word)<=6,word)
                    res=[(a+c*b)%3 for a,b in zip(res,apply(word,i))]
            require(res==x+[0]*(8-len(x)),("seed",res))
    scaled=[288*x for x in cuts]
    for d in range(2,6):
        w=3*d+2
        if d>2:scaled=extend(scaled,w-3)
        y=readings(w,scaled)[2]*Q(3,2)**w
        residue=y.numerator*pow(y.denominator,-1,3)%3
        require(residue==jcalc(d),("direct words",w,residue))
    print("PASS: primitive seed, eight profiles, full cuts through weight 17.")



def jcalc(d):
    # n(1)=[s^0] (R/(H-1))/(1-s); D=(z^{d+1}-1)/(z-1)+d+1
    from math import comb
    n=2*d+4
    # h=(1-s)^-5-9d/2
    m=3
    while m<=n:m*=3
    exponent=((-10-9*d)*pow(2,-1,m))%m
    h=[(-1)**i*comb(exponent,i)%3 for i in range(n+1)]
    # (H-1)(1-s)(1+s)^2/s
    den=[0]*n
    for i in range(1,n+1):
        for k,c in enumerate([1,1,-1,-1]):
            if i-1+k<n:den[i-1+k]+=c*h[i]
    # numerator R * s^{2d} * (1+s)^2 :
    # [(s+1-d+d/s²)/(1-s)^3−d−1]*(1+s)^2 - s² + (s-1)^{d+1}*s^{-2d}
    # z-1=-(1+s)^2/s²
    a=[0]*n
    for i in range(d+2): a[i]+=(-1)**(d+1-i)*comb(d+1,i)
    for k,c in enumerate([1,2,1]):
        if 2*d+k<n:a[2*d+k]-=(d+1)*c
        for j,x in enumerate([d,0,1-d,1]):
            for i in (0,3):
                if 2*d-2+j+k+i<n:a[2*d-2+j+k+i]+=x*c
    a[2*d+2]-=1
    coeff=[]
    for i in range(2*d+2):
        coeff.append((a[i]-sum(c*den[i-j] for j,c in enumerate(coeff)))*den[0]%3)
    return coeff[-1]

# Polynomial multiplication and repeated Cartier decimation.


def mul(*aa):
    y=[1]
    for t in aa:
        z=[0]*(len(y)+len(t)-1)
        for i,b in enumerate(y):
            if b:
                for j,c in enumerate(t):z[i+j]=(z[i+j]+b*c)%3
        y=z
    return y


def pw(a,n):
    c=[1]
    for i in range(n):c=mul(c,a)
    return c



def cart(l,k):
    v=l+1;e=2
    p=mul([(-1)**(l+1)],pw([1,2],5))
    for j in range(k):
        new=(v+2)//3
        p=mul(p,pw([1,1],3-e),pw([0,2,2,1,1,1],3*new-v))[::3]
        v,e=new,1
    require(v==1 and p[0]==0 and len(p)<=6,("degree",l,k))
    return tuple(p[1:]+[0]*(6-len(p)))


def compute(limit,low=1):
    L=2*limit//9
    k=1
    while 3**k<=L+1:k+=1
    Z=3**k
    DD=mul([1,1],[2,2,1,1,1])
    m=[[1]]; tab=[]
    for i in range(Z):
        row=m[-1]
        tab.append([(t,v) for t,v in enumerate(row) if v])
        m.append(mul(row,[1,2])[:L+1])
    # multiply P_a = (s-1)^a / DD
    pp=[]
    for i in range(2*limit+1):
        pp.append(((not i)-sum(DD[j]*pp[i-j] for j in range(1,min(i,5)+1)))*2%3)
    cs=[]
    weighted=[[1]]
    for i in range(L):
        u=weighted[-1]
        weighted.append([(x-y)%3 for x,y in zip([0]+u,u+[0])])
    for h in range(k,k+4):
        rr=[cart(i,h) for i in range(L+1)]
        require(all(rr[i]==cart(i,h+4) for i in range(L+1)),("period",h))
        cs.append([[sum(weighted[i][j]*rr[i][q] for i in range(j,L+1))%3 for q in range(5)] for j in range(L+1)])
    good=[[] for _ in range(4)]; m=pow(2,-1,Z)
    residues=[]
    for a in range(1,limit+1):
        pp=[(u-v)%3 for u,v in zip([0]+pp,pp)]
        if a<low:continue
        dots=[[0]*5 for _ in range(L+1)]
        for j in range(L+1):
            for t,y in tab[-a*j*m%Z]:
                m0=2*a-9*t
                if m0<0:break
                for q in range(min(5,m0+1)):dots[j][q]+=y*pp[m0-q]
        vals=[]
        for z,c in enumerate(cs):
            r=(2+sum(t*y for q,d in zip(c,dots) for t,y in zip(q,d)))%3
            if r:good[z].append(a)
            vals.append(r)
        residues.append(vals)
    return k,good,residues



def main():
    check_seed()
    require(jcalc(100) == 1, "depth one hundred at weight 302")
    print("PASS: the Laurent formula at d=100 reads 1 modulo 3.")
    k,g,vals=compute(2)
    require(k==1 and vals==[[1,2,1,2]]*2, vals)
    print("PASS: d=3^k and 2*3^k for every k>=1:",vals)
    for size in [8,18]:
        k,_,rows=compute(size)
        for a,line in enumerate(rows,1):
            require(line[0]==jcalc(a*3**k),("direct Laurent",k,a))
    print("PASS: 26 independent Laurent expansions.")
    k,g,_=compute(2400,800)
    require(k==6 and list(map(len,g))==[1091,1064,1096,1070],"grid")
    for j,row in enumerate(g):
        ratio,a,b=max((Q(y,x),x,y) for x,y in zip(row,row[1:]+[3*g[(j+1)%4][0]]))
        print(k+j,len(row),row[0],row[-1],ratio,(a,b))
        require(ratio<=Q(151,150),"ratio")
    print("PASS: infinite record liminf >= 50/151.")

if __name__=="__main__":
    main()
