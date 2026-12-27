"""Finite cell checks of the product bound; cubic (3x2x2) and 4D grids."""
from itertools import product
from math import prod, lcm

def audit(width, inside):
    d=len(width)
    cells=list(product(*(range(len(x)) for x in width)))
    volume=[prod(wx[i] for wx,i in zip(width,c)) for c in cells]
    r=[sum(w[:k]) for w,k in zip(width,inside)]
    anchor=prod(r)
    lines=[[[j for j,u in enumerate(cells) if u[:i]+u[i+1:]==v[:i]+v[i+1:]] for i in range(d)] for v in cells]
    core=sum(1<<j for j,c in enumerate(cells) if all(k<b for k,b in zip(c,inside)))
    ranges=[range(b,sum(w)+1) for b,w in zip(r,width)]
    scale=prod(lcm(*rg) for rg in ranges)
    # Compute all three cell weights using exact integer arithmetic.
    denominators=[]
    for j,axes in enumerate(lines):
        weights=[]
        for i,segment in enumerate(axes):
            mask=sum(1<<k for k in segment)
            table={}
            for s in range(1<<len(segment)):
                subset=[k for bit,k in enumerate(segment) if s>>bit&1]
                if j not in subset:continue
                area=sum(width[i][cells[k][i]] for k in subset)
                outside=sum(width[i][cells[k][i]] for k in subset if cells[k][i]>=inside[i])
                table[sum(1<<k for k in subset)]=(r[i]+outside,max(r[i],area))
            weights.append((mask,table))
        denominators.append(weights)
    equal=covered=0
    for subset in range(1<<len(cells)):
        if not subset&core:continue
        covered+=1
        left=middle=right=0
        for j,v in enumerate(volume):
            if not subset>>j&1:continue
            if core>>j&1:left+=scale*v
            a=b=1
            for mask,table in denominators[j]:
                i,k=table[subset&mask]
                a*=i;b*=k
            middle+=(scale//a)*v*anchor
            right+=(scale//b)*v*anchor
        if not left<=middle<=right:
            raise ArithmeticError((width,inside,subset,left,middle,right))
        equal+=left==middle
    print(f"{width} {inside}: {covered} nonempty core incidences; {equal} product equalities")
if __name__=="__main__":
    audit(((1,2,3),(3,2),(2,5)),(2,1,1))
    audit(((1,2,3),(3,2),(2,5)),(1,1,1))
    audit(((1,3),(3,1),(4,2),(2,1)),(1,1,1,1))
