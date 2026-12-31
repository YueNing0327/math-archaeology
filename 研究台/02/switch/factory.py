"""Construct strictly positive doubly stochastic examples with prescribed switch blind spots."""
import argparse,json,sys,itertools
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parent))
from observe import need,show,zeros,add,mul,scale,transpose,analyze,cost_floor

def layout(order,cuts):
    need(type(order)==type(cuts)==int and order>=2 and 0<=cuts<order,'need 0 <= cuts < order and order >= 2')
    b=order-cuts;q,s=divmod(order,b)
    return [q+1]*s+[q]*(b-s)

def system(plans,mode='positive',*,hidden=None,letters=None):
    """Each branch is a product of determinants; branches may share only the terminal."""
    need(mode in ('positive','signed'),'unknown form')
    need(plans and all(part and all(type(x)==int and 1<=x<=20 for x in part) and sum(part)>=2 for part in plans),'bad block lengths')
    active=1+sum(sum(2**t-1 for t in part)-1 for part in plans)
    size=active if hidden is None else hidden+1
    need(size>=active,'not enough hidden states')
    need(size<=256,'more than 255 hidden states; use theory formula rather than dense expansion')
    k=max(2,max(map(max,plans))) if letters is None else letters
    need(type(k)==int and max(map(max,plans))<=k<=26,'1..26 letters, enough for the longest block')
    alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZ'[:k]
    ops={a:zeros(size,size) for a in alphabet}
    next_node=1
    for parts in plans:
        start=0
        for j,t in enumerate(parts):
            nodes={0:start}
            for mask in range(1,1<<t):
                if mask==(1<<t)-1 and j==len(parts)-1:nodes[mask]=0
                else:
                    nodes[mask]=next_node;next_node+=1
            for mask in range((1<<t)-1):
                for i in range(t):
                    if mask>>i&1:continue
                    s=(-1)**((mask>>(i+1)).bit_count())
                    ops[alphabet[i]][nodes[mask]][nodes[mask|1<<i]]+=s
            start=nodes[(1<<t)-1]
    need(next_node==active,'wrong vertex count')
    return embed(ops,mode)

def embed(ops,mode):
    if mode=='signed':return dict(visible=1,matrices={k:show(v) for k,v in ops.items()})
    size=len(next(iter(ops.values())))
    # H_0 is a visible, zero-mean contrast. Others have zero sum in the first group.
    n=size+1
    H=[[Q(1)]*j+[-Q(j)]+[Q(0)]*(n-1-j) for j in [size,*range(1,size)]]
    dual=[[x/sum(v*v for v in row) for x in row] for row in H]
    dual=transpose(dual)
    E={a:mul(dual,mul(S,H)) for a,S in ops.items()}
    bound=max(abs(x) for m in E.values() for u in m for x in u)
    epsilon=1/(2*n*bound)
    J=[[Q(1,n)]*n for i in range(n)]
    return dict(groups=[0]*size+[1],matrices={k:show(add(J,v,epsilon)) for k,v in E.items()})

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--order',type=int,default=2);p.add_argument('--cuts',type=int,default=1)
    p.add_argument('--plans',help='alternative branch layout; e.g. 2,2;2,1,1,1;1,1,1,1,1,1')
    p.add_argument('--signed',action='store_true');p.add_argument('--audit',action='store_true')
    args=p.parse_args()
    try:
        branches=([list(map(int,z.split(','))) for z in args.plans.split(';')]
                  if args.plans else [layout(args.order,args.cuts)])
        md=system(branches,'signed' if args.signed else 'positive')
        print(json.dumps(analyze(md) if args.audit else md,indent=2))
    except (ValueError,ArithmeticError) as e:p.error(str(e))
if __name__=='__main__':main()
