"""Strict nine-site example and derivative certificate for signed Gateaux data."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_secants import G,D,FULL,require,root,decimal,dot,products,positive_inverse

def secants():
    cells=range(128)
    check=min(128**2*(G[i+1][j+1]+G[i][j]-G[i+1][j]-G[i][j+1]-8)
              for i in cells for j in cells)
    lower=Q(check,D)
    require(lower>Q(3826,10000))
    print('All 16384 grid secant pairs >=',decimal(lower,False))
    require(lower-Q(14,128)>Q(27,100))
    print('Derivative inner product >=',decimal(lower-Q(14,128),False))
    diam=max(128**2*(G[i][i]+G[i+1][i+1]-2*G[i][i+1]+8)
             for i in cells)
    velocity=root(Q(diam,D))+Q(7,256)
    require(velocity<Q(11,10))
    require(Q(4,5)+Q(1,8)+Q(4,13)>Q(11,10)**2)
    print('Derivative norm <=',decimal(velocity,True))
    # H(x;y) without the constant K(y,y); each entry errs by < 6/D.
    H=[[G[i][i]+2*G[i][j] for j in range(129)] for i in range(129)]
    first=max(128*(H[i+1][128]-H[i][128]+12) for i in range(32,128))
    second=max(128**2*(H[i][j]-2*H[i+1][j]+H[i+2][j]+24)
               for i in range(32) for j in range(129))
    a=Q(first,D)+Q(24,256)
    b=Q(second,D)+Q(84,128)+Q(27,256)
    require(a<Q(-8,100) and b<Q(-9,100))
    print('H_x on right <=','-'+decimal(-a,False))
    print('H_xx on left <=','-'+decimal(-b,False))

def prod(A,B):
    return products(A,list(zip(*B)))

def trace(A):
    return sum(row[i] for i,row in enumerate(A))

def quad(A,v):
    return dot(v,[dot(r,v) for r in A])

p=[Q(i,16) for i in [1,2,2,2,2,2,2,2,1]]
q1=[Q(i,10**6) for i in [142082,275099,231118,167188,112476,57685,14352,0,0]]
q2=[Q(i,10**6) for i in [0,0,31156,92051,140907,180374,211395,227544,116573]]
I=range(8)
target=Q(3312,10**9)
require(FULL==(0,8,24,43,63,84,103,120,128) and D==10**38)
require(sum(p)==sum(q1)==sum(q2)==1 and min(p)>0)
require(all(min(q)>=0 and len(q)==9 and q.count(0)==2 for q in [q1,q2]))

def profile(shift):
    signed=[[Q((-1)**(i+j)*G[a][b]+shift*(i==j),D)
             for j,b in enumerate(FULL)] for i,a in enumerate(FULL)]
    positive_inverse(signed)
    # Use W=(u_1-u_9,...,u_8-u_9) as affine coordinates.
    gram=[[signed[i][j]-signed[i][8]-signed[8][j]+signed[8][8] for j in I] for i in I]
    Gi=positive_inverse(gram)
    P=[[p[i]*int(i==j)-p[i]*p[j] for j in I] for i in I]
    Pi=positive_inverse(P)
    R=prod(Gi,Pi)
    tr=trace(R)
    e2=(tr*tr-trace(prod(R,R)))/2
    require(tr>0 and e2>0)
    return tr/e2,quad(signed,p),gram,Pi,R,tr,e2

def verify_example():
    lo,nlo,*_=profile(-18)
    hi,nhi,A,Pi,R,tr,e2=profile(18)
    upper=root(nhi)
    lower=nlo/root(nlo)
    print('Norm',decimal(lower,False),decimal(upper,True))
    print('Old F7',decimal(lo,False),decimal(hi,True))
    require(hi>=lo>Q(38815,10**10))
    require(lo>Q(1,10**6)+upper/500)
    require(target<Q(1,10**6)+lower/500)
    # target>F0 iff (tr - 1/target) I - R is positive in the metric A.
    positive_inverse([[A[i][j]*(tr-1/target)-Pi[i][j] for j in I] for i in I])
    # A B = A - (tr Pi - Pi R)/e2.
    PR=prod(Pi,R)
    inv=positive_inverse([[A[i][j]-(tr*Pi[i][j]-PR[i][j])/e2 for j in I] for i in I])

    x=[q1[i]-p[i] for i in I]
    y=[q2[i]-p[i] for i in I]
    z=[(5*x[i]+6*y[i])/11 for i in I]
    d2=(5*quad(A,x)+6*quad(A,y))/11
    g2=quad(inv,[dot(r,z) for r in A])
    print('Test pair d^2 <=',decimal(d2,True),'g^2 <=',decimal(g2,True))
    require(d2<hi/2 and (hi/2-d2)**2>2*g2*hi)
    print('Remove one covariance direction:',
          decimal(d2+2*root(g2*hi/2),True),'<',decimal(hi/2,False))
    require(d2<target<hi and (target-d2)**2>4*g2*(hi-target))
    print('V7 <=',decimal(target,True))
    q=root(nlo+target)-lower
    print('Old sufficient expression >=',decimal((nhi+lo)/root(nhi+lo)-upper,False))
    print('Improved C7-B <=',decimal(q,True))
    require(q<Q(1,1000))

if __name__=='__main__':
    secants()
    verify_example()
