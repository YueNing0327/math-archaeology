"""Dyadic end cells for the eight-dimensional F8 certificates."""
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from spectral import (Q,R,F,P,K,D,Z,U,M,SCALE,CONTROLS,REST,sample,dot,
                       axis_vectors,cube_root,isqrt,subdivide,require)


def uniform(g, V):
    first,last,unit=g['interval']
    require(unit in (2,4) and 0<=first<last<=M*unit)
    l=first//unit
    r=(last+unit-1)//unit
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
    def cell(rows,den,ini,depth,left,right):
        if right<=first or left>=last:
            return 0
        if left<first or right>last:
            require((left+right)%2==0 and right-left>=2)
            mid=(left+right)//2
            a,b=subdivide(rows)
            return max(cell(a,den*2**(R-1),ini,depth+1,left,mid),
                       cell(b,den*2**(R-1),ini,depth+1,mid,right))
        for row in rows:
            vals=[dot(row,[inner[ini+i,ini+j] for j in range(R)]) for i in range(R)]
            hi=dot(row,vals)+U*sum(map(abs,row))**2
            if hi*limit.denominator>limit.numerator*den**2:
                require(depth<15)
                return max(cell(z,den*2**(R-1),ini,depth+1,left,right) for z in subdivide(rows))
        return depth
    deepest=0
    for k in range(l,r):
        ini=min(max(l,k-R//2+1),r-R+1)
        deepest=max(deepest,cell(CONTROLS[k-ini],SCALE,ini,0,k*unit,(k+1)*unit))
    return h,deepest


def check(g):
    n=g['count']
    x=g['nodes']
    require(type(g['h'])==int and all(type(v)==int for v in x+g['interval']+g['w']))
    require(all(type(v)==int for row in g['axes'] for v in row))
    require(n==8 and len(x)==n and all(0<=v<=M*K for v in x))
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
    l,r,unit=g['interval']
    print('rank',n,'window',l,r,'denominator',unit,'depth',depth,'bound >=',L)
    return L


GOALS={122:1704,126:1533}


def certificates():
    rows=json.loads((HERE/'refined_spectra.json').read_text(encoding='ascii'))
    scores={}
    for row in rows:
        key=tuple(row['interval'])
        require(key not in scores)
        scores[key]=check(row)
    require(len(scores)==20)
    for d,n in [(122,2),(126,4)]:
        values=[scores[a,a+d*n+1,n] for a in range((128-d)*n)]
        require(min(values)>=GOALS[d])
        print('D <=',d,'windows',len(values),'F8 >=',min(values))
    return scores


if __name__=='__main__':
    certificates()
