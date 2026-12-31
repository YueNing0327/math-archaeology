"""Exact lower examples for the number of switches with fixed positive ticket quotas."""
from __future__ import annotations
from pathlib import Path
import sys,json,argparse
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parent))
from factory import system,embed
from observe import ticket_bound,need,zeros,analyze

def construction(h,m,D):
    need(type(h)==type(m)==type(D)==int and h>=1 and 1<=m<=26 and D>=m,'positive h, 1..26 letters, D>=m')
    k=ticket_bound(h,m,D-m);q=D-m
    lin=lambda i,j:tuple(D*(l==i)-j for l in range(m))
    delta=lambda i:tuple(int(l==i) for l in range(m))
    det=(delta(0),delta(1))
    if k is None:return [(lin(0,1),),(delta(0),)]
    if not k:return [(delta(0),),(delta(0),)]
    if q in (1,2):
        return [(lin(0,1+i%(q+1)),) for i in range(h+1)]
    if q!=3 or m==2:return [det]*k
    if m==3:
        # The kernels are (3,2,1) and (2,3,1), up to scale.
        ends=[(tuple(int(j==0)-p*int(j==2) for j in range(3)),tuple(int(j==1)-r*int(j==2) for j in range(3))) for p,r in [(3,2),(2,3)]]
        n,extra=divmod(k-1,3)
        out=[ends[0]]
        for j in range(n):
            x=j%2;y=1-x
            out.extend([(lin(i,a),) for i,a in [(x,1),(x,2),(y,1),(y,2),(x,1)]])
            out.append(ends[y])
        return out+[ends[0]]*extra
    n,extra=divmod(k-1,2)
    # On the surviving grid after removing counts 1,2 for letter 0,
    # base=(3,1,...,1) plus one unit.  lin(i,base_i) is its dual.
    ends=[(lin(2,1),lin(3,1)),(lin(0,3),lin(1,1))]
    out=[ends[0]]
    for j in range(n):
        out.extend([(lin(0,1),),(lin(0,2),),ends[(j+1)%2]])
    return out+[ends[0]]*extra

def example(h,m,D,positive=True):
    need(h<=100,'dense examples support h<=100')
    factors=construction(h,m,D)
    letters='ABCDEFGHIJKLMNOPQRSTUVWXYZ'[:m]
    ops={a:zeros(h+1,h+1) for a in letters}
    def arc(i,j,v,w):
        for s,a in enumerate(letters):ops[a][i][j]+=v[s]*w
    start=0;next_id=1
    for j,f in enumerate(factors):
        branch=j+1<len(factors)
        target=next_id if branch else 0
        next_id+=int(branch)
        if len(f)==1:arc(start,target,f[0],1)
        else:
            x,y=f
            arc(start,next_id,x,1);arc(next_id,target,y,1)
            arc(start,next_id+1,y,1);arc(next_id+1,target,x,-1)
            next_id+=2
        start=target
    need(next_id<=h+1,'construction too large')
    return embed(ops,'positive' if positive else 'signed')

def description(h,m,D):
    T=construction(h,m,D)
    return dict(h=h,letters=m,tickets=D,max_changes=ticket_bound(h,m,D-m),
                order=sum(map(len,T)),effective_hidden=sum(2**len(x)-1 for x in T)-1,
                linear_or_wedge=T)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('h',type=int);cli.add_argument('m',type=int);cli.add_argument('D',type=int)
    cli.add_argument('--front',action='store_true',help='print the tensor factors instead of matrices')
    cli.add_argument('--signed',action='store_true')
    cli.add_argument('--audit',action='store_true')
    args=cli.parse_args()
    try:
        if args.front:
            need(args.h<=20000,'front model limited to 20000 states')
            ans=description(args.h,args.m,args.D)
        else:
            ans=example(args.h,args.m,args.D,not args.signed)
            if args.audit:ans=analyze(ans,tickets=args.D)
        print(json.dumps(ans,indent=2))
    except (ValueError,ArithmeticError) as err:cli.error(str(err))
