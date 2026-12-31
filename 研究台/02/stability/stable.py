"""Check a uniform long-run error budget on exact doubly stochastic input.

The tolerance is an operator norm on the microstate space, not a frequency.
All matrix and interval comparisons are rational, including long horizons.
"""
from __future__ import annotations
from fractions import Fraction as Q
from pathlib import Path
import sys,json,argparse
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/'switch'))
from observe import add,scale,show,mul,eye,number,need,transpose,setup,matrix_is_probability

def psd(matrix):
    """Symmetric matrix; use Schur complements with exact zero-pivot handling."""
    a=[r[:] for r in matrix]
    need(a==transpose(a),'expected a symmetric matrix')
    for i,row in enumerate(a):
        p=row[i]
        if p<0:return False
        if not p:
            if any(row[i+1:]):return False
            continue
        for j in range(i+1,len(a)):
            c=a[j][i]/p
            if c:
                for k in range(i+1,len(a)):a[j][k]-=c*a[i][k]
    return True

def norm2sq(A,bound):
    return psd(add(scale(eye(len(A)),bound),mul(A,transpose(A)),-1))

def interval_pow(x,n,bits=110):
    need(0<=x<=1 and type(n)==int and n>=0,'bad power')
    scale=1<<bits
    lo=x.numerator*scale//x.denominator;hi=-((-x.numerator*scale)//x.denominator)
    a=b=scale
    while n:
        if n&1:
            a=a*lo//scale;b=(b*hi+scale-1)//scale
        lo=lo*lo//scale;hi=(hi*hi+scale-1)//scale
        n>>=1
    return Q(a,scale),Q(b,scale)

def rate(rho,n,bits=110):
    need(0<=rho<=1 and type(n)==int and n>=0,'bad rate')
    if n<2:return Q(0),Q(0)
    k=n*(n-1)//2
    return tuple(y*k for y in interval_pow(rho,n-2,bits+2*n.bit_length()))

def peak(rho):
    need(0<=rho<1,'need a mixing bound 0 <= rho < 1')
    if rho==0:return [2]
    q=(1+rho)/(1-rho)
    return [int(q),int(q)+1] if q.denominator==1 else [int(q)+1]

def budget(doc,rho,epsilon=None,bits=64):
    need('groups' in doc,'use uniform group averages, groups required')
    M,L,R,*_=setup(doc)
    n=len(R)
    need(all(matrix_is_probability(a) and matrix_is_probability(transpose(a)) for a in M.values()),'not doubly stochastic')
    P=mul(R,L);F=add(eye(n),P,-1)
    J=[[Q(1,n)]*n for _ in range(n)]
    times=peak(rho)
    A={a:add(K,J,-1) for a,K in M.items()}
    over=[key for key,v in A.items() if not norm2sq(v,rho*rho)]
    need(not over,'contraction claim fails for: '+','.join(over))
    E={key:[mul(mul(P,m),F),mul(mul(F,m),P)] for key,m in A.items()}
    def bounded(c):return all(norm2sq(x,c) for pair in E.values() for x in pair)
    if epsilon is None:
        need(1<=bits<=200,'bits out of range')
        if bounded(Q(0)):lo=epsilon=Q(0)
        else:
            lo=Q(0);epsilon=rho*rho
            for _ in range(bits):
                mid=(lo+epsilon)/2
                if bounded(mid):epsilon=mid
                else:lo=mid
        measured=[str(lo),str(epsilon)]
    else:
        need(epsilon>=0 and bounded(epsilon),'two-step tolerance claim fails')
        measured=None
    l,h=rate(rho,times[0])
    return dict(states=n,letters=list(A),rho=str(rho),epsilon=str(epsilon),measured=measured,
                peak_steps=times,sharp_linear_coefficient=[str(l),str(h)],
                certified_all_times_upper=str(h*epsilon),display_upper=float(min(h*epsilon,2)),
                trivial_cap_applied_to_display=h*epsilon>2,
                policy='Euclidean operator norm after group lift to microstates')

def sharp(rho,s):
    need(Q(0)<rho<=1 and 0<s<rho/8,'choose 0<s<rho/8')
    u=[1,-1,0];v=[1,1,-2]
    X=[[Q(i*j+k*l) for j,l in zip(v,u)] for i,k in zip(u,v)]
    J=[[Q(1,3)]*3 for i in range(3)]
    a=add(add(J,add(eye(3),J,-1),rho-8*s),X,s)
    need(all(min(x)>0 for x in a),'not positive')
    return dict(groups=[0,0,1],matrices={'A':show(a)})

def slow(k,uniform=False):
    need(type(k)==int and 2<=k<=10**9,'choose 2<=k<=1e9')
    p=Q(1,k)
    w=[Q(1)]*3 if uniform else [Q(1),p*p,p]
    pi=[x/sum(w) for x in w]
    def lump(g):
        L=[[Q(0) if a!=i else pi[j]/sum(pi[t] for t,s in enumerate(g) if s==a) for j,i in enumerate(g)] for a in [0,1]]
        R=[[Q(a==i) for i in [0,1]] for a in g]
        return L,R
    L,R=lump([0,0,1]);P=mul(R,L);U=mul(*reversed(lump([0,1,1])))
    J=[pi]*3
    a=add(add(scale(eye(3),1-p-p**4),U,p),J,p**4)
    b=mul(mul(P,a),P)
    for m in [a,b]:
        need(matrix_is_probability(m) and min(map(min,m))>0 and all(pi[i]*m[i][j]==pi[j]*m[j][i] for i in range(3) for j in range(3)),'not reversible')
    return [{'matrices':{'A':show(t)},'lift':show(L),'read':show(R)} for t in [a,b]],pi

def escape(k,uniform=False):
    models,pi=slow(k,uniform)
    w=pi[0]*pi[2]/((pi[0]+pi[1])*(pi[2]+pi[1]))
    p=Q(1,k)
    high=1-p**4;low=high-p;mean=w*high+(1-w)*low
    info={}
    for n in [2,10,100,k**3]:
        a,A=interval_pow(high,n,200);b,B=interval_pow(low,n,200);c,C=interval_pow(mean,n,200)
        lower=(1-pi[2])*(w*a+(1-w)*b-C)
        upper=(1-pi[2])*(w*A+(1-w)*B-c)
        info[str(n)]=dict(interval=[str(max(0,lower)),str(upper)],gap=float(upper))
    return dict(k=k,uniform=uniform,stationary=list(map(str,pi)),ratio=str(w),
                visible_entry=[1,1],observations=info,models=models)

def main():
    cli=argparse.ArgumentParser(description=__doc__);sub=cli.add_subparsers(dest='mode',required=True)
    p=sub.add_parser('check');p.add_argument('input',type=Path);p.add_argument('--rho',required=True,type=Q);p.add_argument('--epsilon',type=Q)
    p=sub.add_parser('sharp');p.add_argument('--rho',type=Q,default=Q(4,5));p.add_argument('--s',type=Q,default=Q(1,10000))
    p=sub.add_parser('slow');p.add_argument('k',type=int);p.add_argument('--uniform',action='store_true')
    o=cli.parse_args()
    try:
        if o.mode=='check':ans=budget(json.loads(o.input.read_bytes()),o.rho,o.epsilon)
        elif o.mode=='sharp':ans=sharp(o.rho,o.s)
        else:ans=escape(o.k,o.uniform)
        print(json.dumps(ans,indent=2))
    except (ValueError,ArithmeticError,TypeError,OSError) as e:cli.error(str(e))
if __name__=='__main__':main()
