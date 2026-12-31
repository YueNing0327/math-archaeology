"""Fixed reliable reading of regular binary tables; nonnegative prices. Python 3.10+."""
from pathlib import Path
from itertools import product
import json, argparse, sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from uniform import need, regular, fixed, decode

def quota(e,s):
    need(type(e) is int and e>=0 and type(s) is int and s>=0,'errors and missing must be nonnegative integers')
    return 1+2*e+s

def unit_count(m,n,r,e=0,s=0):
    regular(m,n,r)
    d=quota(e,s)
    return ((m-1)*(n-1),(m-1)*(n-1)+1,m*n-1,m*n)[d-1] if d<=4 else None

def star(cost):
    m,n=len(cost),len(cost[0])
    if all(x==cost[0][0] for row in cost for x in row):
        return [(0,j) for j in range(1,n)]+[(i,0) for i in range(1,m)]
    rows=tuple(sorted(range(m),key=lambda i:sum(cost[i])))
    cols=tuple(sorted(range(n),key=lambda j:sum(row[j] for row in cost)))
    chain_r=all(all(cost[u][j]<=cost[v][j] for j in cols) for u,v in zip(rows,rows[1:]))
    chain_c=all(all(row[u]<=row[v] for row in cost) for u,v in zip(cols,cols[1:]))
    need((1+m if chain_r else 2**m)*(1+n if chain_c else 2**n)*(m+n) <= 20000000,
         'exact star-forest search limit; use smaller dimensions or ordered prices')
    def subsets(B,chain):
        if chain:return [(),*((x,) for x in B)]
        return [tuple(v for i,v in enumerate(B) if mask>>i&1) for mask in range(1<<len(B))]
    choices_r=subsets(rows,chain_r);choices_c=subsets(cols,chain_c)
    def argbest(f,S):return max(S,key=f) if S else None
    top_r={R:[argbest(lambda i:cost[i][j],R) for j in cols] for R in choices_r}
    top_c={C:[argbest(lambda j:cost[i][j],C) for i in rows] for C in choices_c}
    best=(-1,-1);taken=[]
    for R,C in product(choices_r,choices_c):
        edges=[]
        if R:edges.extend((i,j) for i,j in zip(top_r[R],cols) if j not in C)
        if C:edges.extend((i,j) for i,j in zip(rows,top_c[C]) if i not in R)
        score=(sum(cost[i][j] for i,j in edges),len(edges))
        if score>best:best=score;taken=edges
    return sorted(taken)

def plan(cost,r,errors=0,missing=0):
    need(type(cost) is list and cost and type(cost[0]) is list and cost[0],'empty costs')
    m,n=len(cost),len(cost[0]);regular(m,n,r)
    need(m*n<=20000 and all(type(row) is list and len(row)==n and all(type(x) is int and x>=0 for x in row) for row in cost),'expected rectangular nonnegative integer costs, <=20000 cells')
    d=quota(errors,missing)
    if d>4:return {'status':'impossible','distance':d}
    cells=[(i,j) for i in range(m) for j in range(n)]
    if d==1:unread=fixed(cost)['tree']
    elif d==2:unread=star(cost)
    elif d==3:unread=[max(cells,key=lambda a:cost[a[0]][a[1]])]
    else:unread=[]
    free=set(unread)
    ask=[p for p in cells if p not in free]
    return dict(status='ok',distance=d,read=ask,unread=unread,cost=sum(cost[i][j] for i,j in ask))

def recover(cost,r,answers,errors=0,missing=0):
    record=plan(cost,r,errors,missing)
    if record['status']!='ok':return record
    cells=record['read']
    need(type(answers) is list and len(answers)==len(cells) and all(x is None or type(x) is int and x in (0,1) for x in answers),'answers must be 0, 1, or null, in read order')
    need(answers.count(None)<=missing,'missing budget exceeded')
    known=[(i,j,b) for (i,j),b in zip(cells,answers) if b is not None]
    m,n=len(cost),len(cost[0])
    need(not errors or len(known)*m*n<=12000000,'explicit error decoder limit')
    for k in range(-1,len(known) if errors else 0):
        try:t=decode(m,n,r,[a for j,a in enumerate(known) if j!=k])
        except ValueError:continue
        wrong=[(i,j) for i,j,b in known if int(t[i][j])!=b]
        if len(wrong)<=errors:return dict(status='recovered',table=t,corrected=wrong)
    return dict(status='inconsistent')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('m',type=int);ap.add_argument('n',type=int);ap.add_argument('r',type=int)
    ap.add_argument('--errors',type=int,default=0);ap.add_argument('--missing',type=int,default=0)
    ap.add_argument('--cost',type=Path);ap.add_argument('--answers',type=Path)
    ap.add_argument('--count',action='store_true')
    opt=ap.parse_args()
    try:
        m,n,r,e,s=opt.m,opt.n,opt.r,opt.errors,opt.missing
        if opt.count:
            need(not opt.cost and not opt.answers,'unit count only')
            count=unit_count(m,n,r,e,s)
            out=dict(status='impossible' if count is None else 'ok',minimum_reads=count)
        else:
            need(m>0 and n>0 and m*n<=20000,'dimensions too large for an explicit plan')
            c=json.loads(opt.cost.read_bytes()) if opt.cost else [[1]*n for _ in range(m)]
            need(len(c)==m and len(c[0])==n,'price dimensions')
            out=plan(c,r,e,s) if not opt.answers else recover(c,r,json.loads(opt.answers.read_bytes()),e,s)
        print(json.dumps(out,indent=2))
    except (ValueError,OSError,TypeError,IndexError) as err:ap.error(str(err))
