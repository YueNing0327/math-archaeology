"""Rational upper certificates for a regression from nine fixed components."""
import json
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_secants import G,FULL,D,rest,projection,require,root,stencil,dot,products,decimal
from verify_correlation import positive_inverse

N=129
S=10**14
I9=range(9)
I=range(N)
require(FULL==(0,8,24,43,63,84,103,120,128) and D==10**38)
X=[[G[i][a] for a in FULL] for i in I]
K=[X[a] for a in FULL]
eps=2*N
KpInv=positive_inverse([[Q(x+eps*(i==j),D) for i,x in enumerate(row)] for j,row in enumerate(K)])
A=[[round(S*dot(x,row)/D) for row in KpInv] for x in X]
# S R_i = S v_i - sum_j Aij v_j. The entire Gram upper bound is shifted by eps.
def residual_gram():
    out=[[(G[i][j]+eps*(i==j))*S-dot(A[i],[X[j][h]+eps*(a==j) for h,a in enumerate(FULL)]) for j in I] for i in I]
    return [[S*row[j]-dot(A[j],[row[k] for k in FULL]) for j in I] for row in out]
R=residual_gram()
require(all(R[i][j]==R[j][i] for i in I for j in I))
def check(coeff,k):
    require(len(coeff)==9 and all(len(row)==N and all(type(x)==int for x in row) for row in coeff))
    # H=coeff R coeff^T. Test k^2 (K+)^-1 - H/(D S^4) pos.def.
    cr=products(coeff,R)
    H=products(cr,coeff)
    positive_inverse([[k*k*KpInv[i][j]-Q(H[i][j],D*S**4) for j in I9] for i in I9])
    require(all(H[i][i]<=10**14*D*S**4 for i in I9))
    # Inner product of R_i - L v_i, using X/D instead of exact kernel values.
    XH=products(X,H)
    XC=products(X,list(zip(*cr)))
    denom=D*S
    def pair(i,j):
        return R[i][j]*denom**2-(XC[i][j]+XC[j][i])*denom+dot(XH[i],X[j])
    peak=0
    for i in range(N-1):
        a,rows=stencil(i,N)
        g=[[pair(ind,j) for j in range(a,a+4)] for ind in range(a,a+4)]
        for row in rows:
            require(sum(map(abs,row))<=36)
            peak=max(peak,dot(row,[dot(row,c) for c in g]))
    return root(Q(peak,18**2*D**3*S**4))+Q(36*10**7,D)+(1+k)*rest

if __name__=='__main__':
    q=projection(FULL,[[int(i==j) for i in I9] for j in I9],0,128)
    print('Direct projection',decimal(q,True))
    require(q<Q(591114,10**9))
    data=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    for row,k,rho in zip(data,[224,215,174,89,45,12,1],
                         [252418,256985,280285,348108,397652,465883,536894],strict=True):
        v=check(row,Q(k,1000))
        print('Slope',k,decimal(v,True))
        require(v<Q(rho,10**9))
