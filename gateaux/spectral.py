"""Rational spectral bounds for any eight locations. No floating point.
python -I -B -X utf8 spectral.py   (standard Python 3.10+)
The proposals in spectral.json do not have to be optimal.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, comb, factorial
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify_widths import sample, polynomial, subdivide, dot, SCALE, K, D, M, R, root
from verify_correlation import require

P = 10**20
Z = 10**31
U = 10**8
F = 10**12
require((R,K,D,M)==(12,10**6,10**38,128))
CONTROLS = [polynomial(i) for i in range(R-1)]
REST = Q(4213597*272*factorial(11),100*4*M**12)*root(Q(comb(24,12),4**12))


def axis_vectors(a, G):
    # Integer re-orthogonalization is a shortcut, with direct verification below.
    V=[]
    for row in a:
        u=[int(x)*Z for x in row]
        for z in V:
            gz=[dot(line,z) for line in G]
            top,bot=dot(u,gz),dot(z,gz)
            u=[x-y*top//bot for x,y in zip(u,z)]
        norm=isqrt(dot(u,[dot(line,u) for line in G])//D)
        require(norm>0)
        V.append([x*Z//norm for x in u])
    for i,v in enumerate(V):
        require(sum(map(abs,v))<=10**5*Z)
        gv=[dot(line,v) for line in G]
        for j,z in enumerate(V):
            # |true inner product - Kronecker| <= 10^-20, kernel error 2/D.
            require((abs(dot(z,gv)-int(i==j)*D*Z*Z)+2*10**10*Z*Z)*P<=D*Z*Z)
    return V


def uniform(g, V):
    l,r=g['interval']
    W=g['w']
    n=g['count']
    require(len(V)==n-1 and len(W)==n and W[0]==P)
    require(all(type(w)==int and 0<w<=P-7 for w in W[1:]))
    require(all(a>=b for a,b in zip(W,W[1:])))
    # Coefficients beta in A=I-sum beta_j z_j z_j^*.  Orthogonality loss <=7/P.
    beta=[P-u-7 for u in W[1:]]
    grids=range(l,r+1)
    b={}
    for i in grids:
        row=[sample(i*K,j) for j in g['nodes']]
        b[i]=[dot(row,z)//Z for z in V]
        require(max(map(abs,b[i]))<2*D)
    # b/D approximates <v,z> with error <=(2*10^5+1)/D. Entry error <10^8/D.
    inner={}
    for i in grids:
        for j in range(max(l,i-R+1),i+1):
            val=sample(i*K,j*K)-sum(k*x*y for k,x,y in zip(beta,b[i],b[j]))//(P*D)
            inner[i,j]=inner[j,i]=val
    h=Q(g['h'],F)
    require(REST<h and 0<=l<r<=M and r-l>=R)
    limit=(h-REST)**2*D
    def cell(rows,den,ini,depth):
        for row in rows:
            vals=[dot(row,[inner[ini+i,ini+j] for j in range(R)]) for i in range(R)]
            hi=dot(row,vals)+U*sum(map(abs,row))**2
            if hi*limit.denominator>limit.numerator*den**2:
                require(depth<15)
                return max(cell(z,den*2**(R-1),ini,depth+1) for z in subdivide(rows))
        return depth
    deepest=0
    for k in range(l,r):
        ini=min(max(l,k-R//2+1),r-R+1)
        deepest=max(deepest,cell(CONTROLS[k-ini],SCALE,ini,0))
    return h,deepest


def cube_root(n):
    a,b=0,n+1
    while b-a>1:
        c=(a+b)//2
        if c**3<=n:a=c
        else:b=c
    return a


def check(g):
    n=g['count']
    x=g['nodes']
    require(n in (7,8) and len(x)==n and all(0<=v<=M*K for v in x))
    require(all(len(v)==n for v in g['axes']))
    A=axis_vectors(g['axes'],[[sample(i,j) for i in x] for j in x])
    h,depth=uniform(g,A)
    t,u=g['t'],g['u']
    require(len(t)==len(u)==n and min(t+u)>=0 and all(type(v)==int for v in t+u))
    require(dot(t,t)<=U*U and dot(u,u)<=U*U and u[0]==0)
    require(n==8 or sum(u)==0)
    # Holder: T^2 h^2 >= (sum cube_root((t_i+u_i)^2 w_i))^3.
    S=sum(cube_root((a+b)**2*c*F**3//(U**2*P)) for a,b,c in zip(t,u,g['w']))
    L=isqrt((S**3)//(F*g['h']**2))
    l,r=g['interval']
    print('rank',n,'window',l,r,'depth',depth,'bound >=',L)
    return L


def main():
    windows=json.loads((HERE/'spectral.json').read_text(encoding='utf-8'))
    certified = [(g['count'],*g['interval'],check(g)) for g in windows]
    # Cover each possible left end x and every span <= diameter/128.
    # Near the right end we only need to cover as far as the end of [1,2].
    for rank,diameter,bound in [(8,128,1464),(8,124,1544),(8,120,1730),
                                (8,112,2082),(8,104,2731),(8,100,3167),
                                (7,94,1054)]:
        for start in range(128):
            require(any(n==rank and l<=start and r>=min(start+1+diameter,128)
                        and g>=bound for n,l,r,g in certified))
        if rank==8:
            z=(bound**2-10**6)*10**6//(bound**2+10**6)
            print('span <=',diameter,'/128, denominator >=',bound,
                  'before b, rho sufficient <=',z,'/10^6')
        else:
            print('span <=',diameter,'/128, unconditional bound <= 1/',bound)
    print('Checked',len(certified),'continuous spectral windows.')


if __name__=='__main__':
    main()
