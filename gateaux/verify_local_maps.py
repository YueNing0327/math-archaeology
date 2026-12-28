"""Short supports, arbitrary signs. Standard library; no floating point."""
from pathlib import Path
from fractions import Fraction as Q
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import (G, D, M, FULL, W, dot, products, projection, root,
                          stencil, decimal, rest, require)

S = 10**13
H = S*S*D
GOAL = Q(123,10**5)
E = Q(617,10**6)
ROUNDING = Q(1,10**20)
require(M == 128 and D == 10**38 and FULL == (0,8,24,43,63,84,103,120,128))


def segment(a,b):
    require(0 <= a < b <= M)
    return (1 << b)-(1 << a)


def required(long_window,short_window):
    primary = {segment(i,i+long_window) for i in range(M+1-long_window)}
    left, right = set(), set()
    for i in range(M):
        for j in range(i+long_window,M):
            left.add((1<<i)|segment(j+1-short_window,j+1))
            right.add(segment(i,i+short_window)|(1<<j))
    return primary,left,right


def basis(nodes,coeff):
    """Synthesize six columns; bound squared operator norm by 1.9."""
    require(len(coeff)==6 and all(len(r)==len(nodes) for r in coeff))
    require(all(type(x)==int for r in coeff for x in r))
    size = [sum(map(abs,r)) for r in coeff]
    inner = products([[row[j] for j in nodes] for row in G],coeff)
    gram = products(coeff,list(zip(*(inner[j] for j in nodes))))
    for i,r in enumerate(gram):
        require(10*(sum(map(abs,r))+2*size[i]*sum(size)) <= 19*H)
    return inner,gram,size


CUBIC=[]
for i in range(M):
    h,rows=stencil(i,M+1)
    for c in rows:
        require(sum(map(abs,c))<=36)
        base=dot(c,[dot(c,r[h:h+4]) for r in G[h:h+4]])
        CUBIC.append((h,c,base))


def certify(nodes,entry):
    mask, B, C = entry
    require(type(mask)==int and 0 < mask < 1<<M)
    require(len(B)==6 and all(len(r)==8 for r in B))
    require(all(type(x)==int for r in B for x in r))
    # Input functionals lie EXACTLY in W: integer adjacent sums.
    X,_,ax = basis(FULL,products(B,list(zip(*W))))
    Y,A,ay = basis(nodes,C)
    require(Q(8*sum(ax),S*D) <= ROUNDING)
    worst=0
    for cell in range(M):
        if not mask>>cell&1:
            continue
        for h,c,g in CUBIC[4*cell:4*cell+4]:
            x=[dot(c,r) for r in zip(*X[h:h+4])]
            y=[dot(c,r) for r in zip(*Y[h:h+4])]
            mass=H*sum(map(abs,c))+dot(list(map(abs,x)),ay)
            val=g*H**2-2*H*dot(x,y)+dot(x,[dot(x,r) for r in A])
            worst=max(worst,val+2*mass**2)
    return root(Q(worst,D*(18*H)**2))+ROUNDING+3*rest

def main():
    nodes,trial=json.loads((HERE/'local_windows.json').read_text(encoding='ascii'))
    require(len(set(nodes))==len(nodes) and all(type(i)==int and 0<=i<=M for i in nodes))
    e=projection(FULL,W,0,M)
    require(e<=E and 19*E<=10*GOAL)
    print('W residual <=', decimal(e,True),flush=True)
    groups=required(100,78)
    print('Masks required (whole, left outlier, right outlier):',*(len(g) for g in groups))
    upper=[Q(0)]*3
    for n,entry in enumerate(trial):
        val=certify(nodes,entry)
        if val>GOAL:
            print('Failed mask:',n,decimal(val,True),flush=True)
        require(val<=GOAL)
        for j,g in enumerate(groups):
            done=[m for m in g if entry[0]&m==m]
            if done:
                upper[j]=max(upper[j],val)
                g.difference_update(done)
    require(all(not g for g in groups))
    require(all(t>0 for t in upper))
    print('Rank-six maps:',len(trial))
    print('Residual upper bounds:',*(decimal(t,True) for t in upper))
    print('Certified: C7(z) - ||WU z|| <=',decimal(GOAL,True),'for all indicated short supports.')


if __name__=='__main__':
    main()
