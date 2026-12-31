"""Exact rational boundary-return inference, hidden dimension, and sharp prefix certificates."""
import json,sys,argparse
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from round16.trace.powertrace import number


def require(ok):
    if not ok:raise ValueError("bad boundary sequence")


def zeros(m,n):return [[F(0)]*n for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(a):return list(map(list,zip(*a)))
def show(a):return [list(map(str,r)) for r in a]
def scale(a,t):return [[t*x for x in row] for row in a]


def add(a,b,t=1):
    return [[x+t*y for x,y in zip(row,col)] for row,col in zip(a,b)]


def mul(a,b):
    cols=transpose(b)
    return [[sum((x*y for x,y in zip(row,col) if x and y),F(0))
             for col in cols] for row in a]


def power(a,n):
    z=eye(len(a))
    while n:
        if n%2:z=mul(z,a)
        n//=2
        if n:a=mul(a,a)
    return z


def rref(a):
    a=[row[:] for row in a]
    piv=[]
    for j in range(len(a[0]) if a else 0):
        i=len(piv)
        t=next((k for k in range(i,len(a)) if a[k][j]),None)
        if t is None:continue
        a[i],a[t]=a[t],a[i]
        a[i]=[x/a[i][j] for x in a[i]]
        for k,row in enumerate(a):
            if k!=i and row[j]:
                a[k]=[x-row[j]*y for x,y in zip(row,a[i])]
        piv.append(j)
        if len(a)==len(piv):break
    return piv,a


def null(a,r):
    piv,rows=rref(a)
    j=next(z for z in range(r) if z not in piv)
    v=[F(0)]*r
    v[j]=F(1)
    for i,k in enumerate(piv):v[k]=-rows[i][j]
    return v


def boundary(p,b,n):
    return [row[:b] for row in power(p,n)[:b]]


def first(z):
    # z[0] = I. U_0 = 0, Z = I + U Z.
    b=len(z[0])
    u=[zeros(b,b)]
    for k in range(1,len(z)):
        x=z[k]
        for j in range(1,k):
            x=add(x,mul(u[j],z[k-j]),-1)
        u.append(x)
    return u


def block(m,b,q,p,offset=0):
    return [[x for j in range(p) for x in m[i+j+offset][a]]
            for i in range(q) for a in range(b)]


def select(a,rows,cols):
    return [[a[i][j] for j in cols] for i in rows]


def model(a,m,q,p,H,I,J):
    b=len(a)
    r=len(I)
    K=select(H,I,J)
    shifted=block(m,b,q,p,1)
    aug=[x+y+z for x,y,z in zip(K,select(H,I,range(b)),select(shifted,I,J))]
    _,rows=rref(aug)
    B=select(H,range(b),J)
    return [x+y for x,y in zip(a,B)]+[row[r:] for row in rows]


def matches(P,z):
    b=len(z[0])
    state=eye(len(P))[:b]
    for target in z[1:]:
        state=mul(state,P)
        if any(row[:b]!=t for row,t in zip(state,target)):return False
    return True


def limit_witness(P,b,h,p,q):
    # Add a delayed feedback between the last reachable and last observable directions.
    r=len(P)-b
    extra=h-r
    alt=[row+[F(0)]*extra for row in P]+zeros(extra,b+h)
    if not r:
        if not h:
            alt[0][0]+=1
        else:
            alt[0][b]=alt[-1][0]=F(1)
            for i in range(b,b+h-1):alt[i][i+1]=F(1)
        return alt
    B=[x[b:] for x in P[:b]]
    C=[x[:b] for x in P[b:]]
    D=[x[b:] for x in P[b:]]
    reach,obs=[],[]
    for _ in range(p-1):
        reach.extend(transpose(C))
        C=mul(D,C)
    for _ in range(q-1):
        obs.extend(B)
        B=mul(B,D)
    v,u=null(obs,r),null(reach,r)
    if extra:
        for i in range(r):
            alt[b+i][b+r]=v[i]
            alt[-1][b+i]=u[i]
        for i in range(b+r,b+h-1):alt[i][i+1]=F(1)
    else:
        for i in range(r):
            for j in range(r):alt[b+i][b+j]+=v[i]*u[j]
    return alt


def forecast(P,b,n):
    z=boundary(P,b,n)
    r=len(P)-b
    if not n:
        u=f=zeros(b,b)
    elif not r:
        u=P if n==1 else zeros(b,b)
        f=z
    else:
        B=[x[b:] for x in P[:b]]
        C=[x[:b] for x in P[b:]]
        D=[x[b:] for x in P[b:]]
        u=[row[:b] for row in P[:b]] if n==1 else mul(mul(B,power(D,n-2)),C)
        # [D, E; 0, P]^n, E selects the hidden rows of P.
        Q=[row+[F(0)]*b+unit for row,unit in zip(D,eye(r))]+[[F(0)]*r+row for row in P]
        Y=[row[r:r+b] for row in power(Q,n)[:r]]
        f=add(z,mul(B,Y))
    return dict(step=n,all_returns=show(z),first_returns=show(u),first_time_mass=show(f))


def solve(doc):
    require(type(doc)==dict and {'cap','returns'}<=doc.keys()<= {'cap','returns','predict'})
    h,raw,predict=doc['cap'],doc['returns'],doc.get('predict',[])
    require(type(h)==int and h>=0 and type(raw)==list and raw and type(raw[0])==list and raw[0])
    require(type(predict)==list and all(type(n)==int and n>=0 for n in predict))
    b=len(raw[0])
    z=[eye(b)]
    for mat in raw:
        require(type(mat)==list and len(mat)==b and all(type(row)==list and len(row)==b for row in mat))
        z.append([list(map(number,row)) for row in mat])
    guarantee=2*h+1
    m=first(z[:guarantee+1])[2:]
    L=len(m)
    def finish(P,p,q):
        if not matches(P,z):return dict(status='inconsistent')
        r=len(P)-b
        needed=1+p+q+h-r
        alt=limit_witness(P,b,h,p,q)
        return dict(status='unique',hidden_rank=r,reach=p,observe=q,min_prefix=needed,
                    universal_prefix=guarantee,realization=show(P),
                    witness=dict(alternative=show(alt),first_difference=needed,
                                 predicted=show(boundary(P,b,needed)),
                                 alternative_value=show(boundary(alt,b,needed))),
                    predictions=[forecast(P,b,n) for n in predict])
    if L>=h and all(x==zeros(b,b) for x in m[:h]):return finish(z[1],0,0)
    # No block of the available Hankel matrix may exceed the dimension cap.
    for p in range(1,L+1):
        q=L+1-p
        H=block(m,b,q,p)
        J=rref(H)[0]
        if len(J)>h:return dict(status='inconsistent',rank_lower=len(J))
    for s in range(2,L+1):
        for p in range(max(1,s-h),min(h,s-1)+1):
            q=s-p
            H=block(m,b,q,p)
            J=rref(H)[0]
            rank=len(J)
            if not rank or s+h-rank>L:continue
            I=rref(transpose(H))[0]
            if J[-1]//b!=p-1 or I[-1]//b!=q-1:continue
            candidate=model(z[1],m,q,p,H,I,J)
            if matches(candidate,z):return finish(candidate,p,q)
    if L>=2*h:return dict(status='inconsistent')
    return dict(status='undetermined',universal_prefix=guarantee)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file',type=Path)
    print(json.dumps(solve(json.loads(p.parse_args().file.read_text('utf-8-sig'))),indent=1))
