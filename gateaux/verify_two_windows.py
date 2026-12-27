"""Exact check for two coupled rank-six residual projections on [1,2].

No candidate-fitting software is required.  Python 3.10+ standard library.
"""
import sys, json
from pathlib import Path
from math import factorial, comb, lcm
from fractions import Fraction as Q
HOME = Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_widths import polynomial, SCALE, R
from verify_correlation import require
from verify_sample_count import root, decimal

M,N=128,45
S,D=10**60,10**54
U=10**44
C=10**12
H=D**3 * U**2
BB=Q(44201,1000)
data=json.loads((HOME/'two_windows.json').read_text(encoding='utf8'))
pivots=data["pivots"]
mul=data["mul"]
require(all(type(x)==int and 0<=x<=M for x in pivots) and mul==6 and R==12)
require(4*S>0 and Q(4,S)+Q(4*(N+2),(N+1)*factorial(N+1))<Q(1,D))

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))

def mult(A,B):
    BT=list(zip(*B))
    return [[dot(x,y) for y in BT] for x in A]

def transpose(A):
    return list(zip(*A))

def kernel():
    a=4*M*M
    z=[S*a//(a+i*i) for i in range(2*M*N+1)]
    w=[factorial(N)//factorial(i) for i in range(1,N+1)]
    offsets=[[k*(M+j) for k in range(1,N+1)] for j in range(M+1)]
    G=[[0]*(M+1) for i in range(M+1)]
    for i in range(M+1):
        for j in range(i,M+1):
            value=sum(wx*sum(wy*z[abs(x-y)] for wy,y in zip(w,offsets[j]))
                           for wx,x in zip(w,offsets[i]))
            G[i][j]=G[j][i]=(D*value)//(S*factorial(N)**2)
    return G

def matrices(G,coeff,bound):
    m=len(pivots)
    require(len(coeff)==m and all(len(row)==m for row in coeff))
    require(all(type(v)==int for row in coeff for v in row))
    require(sum(sum(map(abs,row)) for row in coeff) < C*U)
    X=[G[k] for k in pivots]
    Y=mult(coeff,X)
    Z=mult(transpose(X),Y)
    A=[[G[i][j] for j in pivots] for i in pivots]
    H2=mult(transpose(Y),mult(A,Y))
    hs=sum(dot(coeff[i],row) for i,row in enumerate(mult(mult(A,coeff),A)))
    require(hs*10**24+(D*U)**2 <= bound**2 * (D*U)**2 * 10**24)
    return Z,H2

def forms(G):
    A=[[x*10**22 for x in row] for row in data["A"]]
    require(len(data["B"])==2 and all(len(b)==len(pivots) and
                all(len(row)==6 for row in b) for b in data["B"]))
    left,right=[mult(b,transpose(b)) for b in data["B"]]
    mat=[matrices(G,q,k) for q,k in zip((left,right,A),(3,3,BB))]
    def row(i,j):
        g=G[i][j]*(D*U)**2
        a,b,c=[(z[i][j]+z[j][i])*D*U for z,h in mat]
        d,e,f=[h[i][j] for z,h in mat]
        w=g-a+d
        r=g-b+e
        return w+r+mul*f,w-r-mul*c,mul*g
    return [[row(i,j) for j in range(M+1)] for i in range(M+1)]

def controls(W,rows,ini):
    # v polynomial of degree R-1; all three norm forms of degree 2R-2
    n=2*(R-1)
    vectors=[[comb(R-1,k)*x for x in row] for k,row in enumerate(rows)]
    cl=lcm(*(comb(n,i) for i in range(n+1)))
    den=cl*SCALE**2*H
    abc=[]
    for axis in range(3):
        K=[[W[i+ini][j+ini][axis] for j in range(R)] for i in range(R)]
        t=mult(mult(vectors,K),transpose(vectors))
        values=[sum(t[j][k-j] for j in range(max(0,k-R+1),min(k+1,R)))
                 * (cl//comb(n,k)) for k in range(n+1)]
        abc.append(values)
    return abc,den

def split(c):
    n=len(c)-1
    left,right=[],[]
    for k in range(n+1):
        left.append(c[0]<<(n-k))
        right.append(c[-1]<<(n-k))
        c=[x+y for x,y in zip(c,c[1:])]
    return left,right[::-1]

def determinant_ok(a,b,c):
    n=len(a)-1
    # 4 a c - b^2 <= 0, coefficients have a common positive denominator
    for k in range(2*n+1):
        value=sum((4*a[i]*c[k-i]-b[i]*b[k-i])*comb(n,i)*comb(n,k-i)
                  for i in range(max(0,k-n),min(k+1,n+1)))
        if value>0:return False
    return True

def certify(W,limit):
    require(H%limit.denominator==0)
    polys=[polynomial(k) for k in range(R-1)]
    require(all(sum(map(abs,row))<=10000*SCALE for rows in polys for row in rows))
    def check(a,b,c,cell,depth):
        if all(x+y+z<=0 for x,y,z in zip(a,b,c)) or all(x-y+z<=0 for x,y,z in zip(a,b,c)):
            return depth
        if all(2*x>=abs(y) and x>0 for x,y in zip(a,b)) and determinant_ok(a,b,c):
            return depth
        if depth>=15:raise ArithmeticError((cell,depth))
        return max(check(*part,cell,depth+1) for part in zip(split(a),split(b),split(c)))
    deepest=0
    for i in range(M):
        ini=min(max(0,i-5),M+1-R)
        (c,b,a),den=controls(W,polys[i-ini],ini)
        c=[x-den*limit.numerator//limit.denominator for x in c]
        deepest=max(deepest,check(a,b,c,i,0))
    return deepest

def main():
    G=kernel()
    W=forms(G)
    require(Q(2*10000**2,D)*(2+2*mul)*(1+12*C+27*C*C)<Q(1,10**16))
    require(Q(12*C*C,D)<Q(1,10**24))
    limit=Q(817,10**6)**2
    depth=certify(W,limit)
    e=4213597*Q(272,100)*root(Q(comb(24,12),4**12))*factorial(11)/(4*M**12)
    require(e<Q(3,10**12))
    delta=root(limit+Q(1,10**16))+e*(2*(1+3)+3*(1+45))
    coeff=Q(mul,mul-1)*BB**2
    threshold=Q(123,10**7)
    tol=Q(1,1000)
    require(delta<tol and delta**2+coeff*threshold**2 <= tol**2+2*threshold*tol)
    print("grid cells:",M,"Bernstein max depth:",depth)
    print("joint residual norm <=",decimal(delta,True),"operator HS <= 44.201")
    print("C_7^2 <=",decimal(1+coeff,True),"B^2 +",decimal(delta**2,True))
    print("C_7 - B <= 0.001 for B <=",decimal(threshold,False))

if __name__=="__main__":main()
