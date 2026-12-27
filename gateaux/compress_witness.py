"""Compress a 129-point signed-error certificate on [1,2] without subset search.
Python 3.10+; standard library. No floating-point decisions. Dependencies:
verify_sample_count.py, verify_correlation.py. All three stay in this folder.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_sample_count import gram, M, T, ERR, PROPOSALS, require, root


def null_direction(rows):
    """A nonzero vector in the nullspace of a short, wide rational matrix."""
    a = [list(map(Q, row)) for row in rows]
    width = len(a[0])
    pivots = []
    for j in range(width):
        pos = len(pivots)
        found = next((r for r in range(pos, len(a)) if a[r][j]), None)
        if found is None:
            continue
        a[pos], a[found] = a[found], a[pos]
        val = a[pos][j]
        a[pos] = [u/val for u in a[pos]]
        for r in range(pos+1, len(a)):
            if a[r][j]:
                val = a[r][j]
                a[r] = [u - val*v for u, v in zip(a[r], a[pos])]
        pivots.append(j)
    z = [Q(0)]*width
    z[next(j for j in range(width) if j not in pivots)] = Q(1)
    for row, j in reversed(list(zip(a,pivots))):
        z[j] = -sum(u*v for u,v in zip(row,z))
    require(any(z) and all(sum(u*v for u,v in zip(row,z))==0 for row in rows))
    return z


def compress(weights, directions, scores):
    """Preserve nonnegative mass and linear moments; never lower signed score.

    For signed input, give absolute weights, multiply each column and score
    by its original sign, and restore signs to the returned masses.
    """
    size=len(weights)
    require(all(x>=0 for x in weights) and sum(weights)==1)
    active={i:Q(w) for i,w in enumerate(weights) if w}
    limit=len(directions)+1
    while len(active)>limit:
        block=list(active)[:limit+1]
        z=null_direction([[1]*len(block)] + [[row[i] for i in block] for row in directions])
        if sum(scores[i]*v for i,v in zip(block,z))<0:
            z=[-v for v in z]
        step=min(active[i]/(-v) for i,v in zip(block,z) if v<0)
        for i,v in zip(block,z):
            active[i]+=step*v
            require(active[i]>=0)
            if not active[i]:
                del active[i]
    require(sum(active.values())==1)
    for row in directions:
        require(sum(active[i]*row[i] for i in active)==sum(w*x for w,x in zip(weights,row)))
    require(sum(active[i]*scores[i] for i in active)>=sum(w*x for w,x in zip(weights,scores)))
    return active


def round_masses(weights, denominator):
    floors={i:int(p*denominator) for i,p in weights.items()}
    rank=sorted(weights,key=lambda i:weights[i]*denominator-floors[i],reverse=True)
    for i in rank[:denominator-sum(floors.values())]:
        floors[i]+=1
    require(sum(floors.values())==denominator)
    return {i:v for i,v in floors.items() if v}


def certify(numerators, scores):
    """scores[i] = sum_j lower bound for T*G(i,j), an integer."""
    count=M+1
    denominator=sum(numerators.values())
    # For the probability average V of all 129 responses, bound ||V|| from above.
    bound=root(Q(sum(scores)+count**2*ERR,T*count**2))
    # Lower bound <W,V>/||V|| and upper bound ||W||, W the short witness.
    inner=Q(sum(num*scores[i] for i,num in numerators.items()),denominator*count*T)
    require(inner>0)
    sq=sum(p*q*gram(i,j) for i,p in numerators.items() for j,q in numerators.items())
    norm=root(Q(sq+ERR*denominator**2,T*denominator**2))
    return Q(1,1000)+inner/bound-norm


def main():
    points=range(M+1)
    weights=[Q(1,M+1)]*(M+1)
    scores=[sum(gram(i,j) for j in points) for i in points]
    print("x_i=1+i/128. R=d=1. Target = normalized kernel average + 0.001.")
    print("Full witness: all 129 points, equal weights. Exact D = 0.001.")
    for length in (3,4,5,6,7,8,9):
        anchors=PROPOSALS[length][1]
        moments=[[gram(k,i) for i in points] for k in anchors]
        compressed=compress(weights,moments,scores)
        print("At most",length,"positions. (index, numerator), common denominator 10000:")
        nums=round_masses(compressed,10000)
        print(sorted(nums.items()))
        value=certify(nums,scores)
        print("  D_subset >= ", value*10**12//1, "/ 10^12")
        if length==9:
            require(value>Q(999,10**6))


if __name__=='__main__':
    main()
