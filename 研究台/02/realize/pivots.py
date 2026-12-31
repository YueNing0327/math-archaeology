"""Build a minimal-family probe panel using only observed truncated entries.

The row-pivot construction does not need an arbitrary completion. It also
supplies new coordinates in which the scalar answer map has constant diagonal.
"""
import argparse,json,sys
from fractions import Fraction as F
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from realize import parse,first_returns,flag,require,word_cost,_unique_object


def pivots(doc,*,minimum=False):
    require('parameters' not in doc,'provide the prefix before choosing parameters')
    b,h,c,spent,N,z,_,_=parse(doc)
    u=first_returns(z)
    L,_,_=flag(u,b,c,spent,N)
    R,_,_=flag(u,b,c,spent,N,reverse=True)
    r=len(L)
    require(r<=h and len(R)==r,'inconsistent prefix')
    require(minimum or h==r,'cap exceeds minimum; pass --minimum to restrict the model class')
    columns=sorted((t['cost'],t['word'],t['index']) for t in R)
    reduction=[]
    pairs=[]
    for i,t in enumerate(L):
        q,x,s=t['cost'],t['word'],t['index']
        row=[u[x+y][s][k] for p,y,k in columns if p+q<=N]
        coeff=[F(i==j) for j in range(i+1)]
        for k,values,g in sorted(reduction):
            if k>=len(row):break   # the whole reduced row is already zero here
            if row[k]:
                a=row[k]/values[k]
                row=[w-a*v for w,v in zip(row,values)]
                for j,w in enumerate(g):
                    coeff[j]-=a*w
        pivot=next((j for j,t in enumerate(row) if t),None)
        if pivot is None:raise ArithmeticError('row rank dropped')
        reduction.append((pivot,row,coeff))
        p,y,j=columns[pivot]
        pairs.append(dict(left=[x,s],left_cost=q,suffix=[y,j],right_cost=p,
                          coefficients=list(map(str,coeff)),diagonal=str(row[pivot])))
    tree={(t['word'],t['index']) for t in L}
    starts=[('',s) for s in range(b)]+sorted(tree)
    tests=[]
    for x,s in starts:
        for a in c:
            t=word_cost(x+a,c)
            if t>N:
                tests.extend((t,x+a,s,j,None,'1') for j in range(b))
            if (x+a,s) not in tree:
                for i,q in enumerate(pairs):
                    if q['left_cost']<t and t+q['right_cost']>N:
                        y,j=q['suffix']
                        tests.append((t+q['right_cost'],x+a+y,s,j,i,q['diagonal']))
    probes=[dict(cost=p,word=w,row=s,column=j,pivot=i,diagonal=d)
            for p,w,s,j,i,d in sorted(tests)]
    return dict(assumed_hidden_rank=r,pivots=pairs,probes=probes)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path)
    ap.add_argument('--minimum',action='store_true')
    opt=ap.parse_args()
    try:
        document=json.loads(opt.input.read_text('utf-8-sig'),object_pairs_hook=_unique_object)
        print(json.dumps(pivots(document,minimum=opt.minimum),indent=2,ensure_ascii=False))
    except (OSError,ValueError) as e:ap.error(str(e))
