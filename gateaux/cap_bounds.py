"""All-sign true squared excess for the nine anchors by facet-dependent caps."""
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from empty_ball import (make_inverse,N,sqrt_down,packet,normals,ceil,
                      require,show,L,S,H,DEN,ERR,cosine_num)

TEST=Q(60613,100)
TOP=H//2
CUT=145*S//100

def faces(M):
    out=[]
    for i in N:
        J=[j for j in N if j!=i]
        out.append([[M[a][b]-M[a][i]*M[i][b]/M[i][i] for b in J] for a in J])
    return out

def signed_sum(M,s):
    return sum(c*i*j for i,row in zip(s,M,strict=True)
               for j,c in zip(s,row,strict=True))

def bounds(AA,BB,s):
    lo,hi=[],[]
    for i,A,B in zip(N,AA,BB,strict=True):
        z=s[:i]+s[i+1:]
        ra=sum(sqrt_down(row[j]) for j,row in enumerate(A))
        rb=sum(1+sqrt_down(row[j]) for j,row in enumerate(B))
        a=Q(ra,L)**2-signed_sum(B,z)
        b=Q(rb,L)**2-signed_sum(A,z)
        require(0<a<=b)
        lo.append(sqrt_down(a))
        hi.append(1+sqrt_down(b))
    return lo,hi

def angle(x):
    # upper bound for arcsin(min(1,TEST / (x/L))), in units 1/S.
    if x<=L*TEST:return TOP
    target=1-(L*TEST/x)**2
    lo,hi=0,TOP
    while hi>lo+1:
        t=(lo+hi)//2
        if max(0,cosine_num(t)+ERR)**2<=target*DEN**2:
            hi=t
        else:
            lo=t
    require(max(0,cosine_num(hi)+ERR)**2<=target*DEN**2)
    return hi

def angular_ceiling(P,theta):
    return [max(theta[j]-P[i][j]+1 for j in N) for i in N]

def lower_sum(d,theta):
    return sum(c*max(0,cosine_num(t)) for c,t in zip(d,theta,strict=True))//DEN

def main():
    A,B=make_inverse(18),make_inverse(-18)
    AA,BB=faces(A),faces(B)
    out=[]
    generic=[]
    for m in range(256):
        s=[1-2*((m>>i)&1) for i in N]
        d,P,_=packet(normals(A,s),normals(B,s))
        lo,hi=bounds(AA,BB,s)
        out.extend((lo[i],hi[i],m,i) for i in N)
        theta=list(map(angle,lo))
        full=angular_ceiling(P,theta)
        val=lower_sum(d,full)
        if val>TEST*L:
            generic.append((val,m))
            continue
        require(m==169)
        theta[1]=CUT
        small=lower_sum(d,angular_ceiling(P,theta))
        other=[min(full[j],max(abs(TOP-P[1][j]),abs(CUT-P[1][j]))+1) for j in N]
        large=lower_sum(d,other)
        print('Sign',m,'branch lower x1e10',small,large)
        require(min(small,large)>TEST*L)
    print('Simple cases',len(generic),'minimum x1e10',min(generic))
    a,b,m,j=min(out)
    print('Boundary minima x1e10',sorted(out)[:4])
    print('Worst root squared increment',show(Q(L,b)),show(Q(L,a),True))
    print('Sufficient r x1e9',ceil((Q(L,a)**2-Q(1,10**6))*500*10**9))
    require(len(generic)==255 and b<=L*TEST)
    require(6061284153038<=a<=b<=6061284153056)
    require((m,j)==(169,1) and sorted(out)[2][0]>b)
    require(Q(L,a)**2<=Q(1,10**6)+Q(860946,500*10**9))

if __name__=='__main__':
    main()
