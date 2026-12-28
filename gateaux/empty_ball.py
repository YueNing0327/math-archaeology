"""Direct two-deletion variance, nine fixed Gateaux sites. Python 3.10+."""
import sys,itertools,math
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_secants import G,D,FULL,positive_inverse,require

N=range(9)
S=10**10          # angle unit
T=10**16          # Gram coordinate unit
L=10**10          # length unit
H=31415926536     # H/(2 S) > pi/2
PAD=100
require(FULL==(0,8,24,43,63,84,103,120,128) and D==10**38)

def make_inverse(shift):
    raw=[[Q(G[i][j]+shift*(i==j),D) for j in FULL] for i in FULL]
    return positive_inverse(raw)

def floor(x):
    return x.numerator//x.denominator

def ceil(x):
    return -floor(-x)

def sqrt_down(x):
    require(x>=0)
    return math.isqrt(floor(x*L**2))

def cosine_num(t):
    # Lower bound on cos(t/S) for 0<=t/S<=4, denominator 34! S^34.
    require(0<=t<=4*S)
    z=t*t
    y=0
    for c in COEF:
        y=y*z+c
    return y

FAC=math.factorial(34)
DEN=FAC*S**34
COEF=[(-1)**j*(FAC//math.factorial(2*j))*S**(34-2*j) for j in range(17,-1,-1)]
ERR=4**36*S**34//(35*36)+1
require(cosine_num(H//2)+ERR<0)

def normals(q,sign):
    b=[[x*si*sj for x,sj in zip(row,sign)] for row,si in zip(q,sign)]
    t=list(map(sum,b))
    c=sum(t)
    require(c>0)
    return [[v-t[i]*t[j]/c for j,v in enumerate(row)] for i,row in enumerate(b)]

def packet(lo,hi):
    d=[sqrt_down(lo[i][i]) for i in N]
    err=sum(hi[i][i]-lo[i][i] for i in N)
    require(0<=err<Q(1,T))
    P=[[0]*9 for _ in N]
    faces=[[0,0] for _ in N]
    for i,j in itertools.combinations(N,2):
        for a,b in [(i,j),(j,i)]:
            for k,m in enumerate((lo,hi)):
                faces[a][k]+=sqrt_down(m[b][b]-m[a][b]**2/m[a][a])+k
        xy=lo[i][j]
        r0=lo[i][i]*lo[j][j]
        r1=hi[i][i]*hi[j][j]
        m0=math.isqrt(floor(r0*T**2))
        m1=math.isqrt(floor(r1*T**2))+1
        require(m0>0)
        c0=min((xy-err)*T/m for m in (m0,m1))
        c1=max((xy+err)*T/m for m in (m0,m1))
        require(-1<c0<=c1<1)
        t=round(math.acos(float(c0))*S)
        require(cosine_num(t-1)>c1*DEN)
        require(cosine_num(t+1)+ERR<c0*DEN)
        P[i][j]=P[j][i]=t
    return d,P,faces

def oddcycles():
    # One ordering per undirected cycle; orient from its smallest label.
    for length in range(3,10,2):
        for i in range(10-length):
            for seq in itertools.permutations(range(i+1,9),length-1):
                if seq[0]<seq[-1]:
                    yield (i,*seq)

ALL=list(oddcycles())
require(len(ALL)==34716)

def seeds(P):
    out=[]
    for C in ALL:
        # Solution of t_i+t_j=2*P_ij along the odd cycle.
        t=P[C[-1]][C[0]]
        for k in range(len(C)-2,-1,-1):
            t=P[C[k]][C[k+1]]-t
        if not -PAD<t<H+PAD:continue
        a={C[0]:t}
        for u,v in zip(C,C[1:]):
            t=2*P[u][v]-t
            if not -PAD<t<H+PAD or any(t+r>2*P[v][i]+PAD for i,r in a.items()):
                break
            a[v]=t
        else:
            require(t+a[C[0]]==2*P[C[-1]][C[0]])
            out.append(a)
    return out

def combine(P,cs):
    for i,a in enumerate(cs):
        yield a
        rest=[b for b in cs[i+1:] if not a.keys()&b.keys() and
              all(t+r<=2*P[v][u]+PAD for u,r in a.items() for v,t in b.items())]
        for b in combine(P,rest):
            yield a|b

def lower_cos(t):
    # arg <= max(0,t)/(2*S). Round the input up to a multiple of 1/S.
    return max(0,cosine_num(max(0,(t+1)//2)))

def search(d,P):
    cs=seeds(P)
    seen=set()
    best=sum(d)
    def visit(a):
        nonlocal best
        k=tuple(sorted(a.items()))
        if k in seen:return
        seen.add(k)
        slack=[min(2*P[i][j]-t for i,t in a.items()) for j in N]
        val=sum(d[i]*lower_cos(PAD-slack[i]) for i in N)//DEN
        best=min(best,val)
        for i,t in enumerate(slack):
            if i not in a and -PAD<t<H+PAD:
                visit({**a,i:t})
    for a in combine(P,cs):
        visit(a)
    return len(cs),len(seen),best

def show(v,up=False):
    a=-((-v*L)//1) if up else v*L//1
    return f'{a//L}.{a%L:010d}'

def main():
    A,B=make_inverse(18),make_inverse(-18)
    tot=seeds0=0
    answers=[]
    for m in range(256):
        signs=[1-2*((m>>i)&1) for i in N]
        d,P,faces=packet(normals(A,signs),normals(B,signs))
        seed,n,interior=search(d,P)
        seeds0+=seed
        tot+=n
        lf=min(f[0] for f in faces)
        uf=min(f[1] for f in faces)
        j=min(N,key=lambda i:faces[i][1])
        answers.append((lf,uf,interior,m,j))
        require(interior-uf>=17303*L//1000)
        if m%32==31:
            print('Processed',m+1,'signs; visited',tot,'states',flush=True)
    print('Cycles per sign',len(ALL),'admitted seeds',seeds0,'states',tot)
    print('Min face',min(answers))
    print('Alternating',answers[170])
    print('Min interior',min(answers,key=lambda row:row[2]))
    print('Min interior-face',min(x[2]-x[1] for x in answers))
    mb,ub,_,_,_=min(answers)
    require((seeds0,tot)==(7761,101231))
    require(mb==answers[64][0] and answers[64][4]==1)
    require(mb>=5174260988685 and ub<=5174260988693)
    require(answers[170][0]>=5400581200832 and answers[170][1]<=5400581200840)
    worst=Q(L,mb)
    print('Root variance between',show(Q(L,ub)),show(worst,True))
    print('Sufficient length x1e9',ceil((worst**2-Q(1,10**6))*500*10**9))
    require(worst**2<=Q(1,10**6)+Q(1367555,500*10**9))

if __name__=='__main__':
    main()
