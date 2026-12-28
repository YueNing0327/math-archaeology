"""Exact checks for the off-cone filtration. No high-weight basis assumption."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb

import verify_ring_edge_shuffle as sums
from verify_ring_edge_depth_finite import require


@lru_cache(None)
def weak(n, size):
    if size == 1:
        return ((n,),)
    return tuple((i,)+tail for i in range(n+1) for tail in weak(n-i, size-1))


@lru_cache(None)
def construct(a, b, c, k):
    """Direct unsorted C^a D^b S^c p^k term."""
    depth = c+k+1
    sign = (-1)**(a+b+c)
    terms = Counter()
    for extra in combinations(range(depth-1), k):
        base = tuple(1+int(i in extra) for i in range(depth-1))+(2,)
        for x in weak(a, depth):
            for y in weak(b, depth):
                word = tuple(t+u+v for t, u, v in zip(base, x, y))[::-1]
                terms[word] += sign
    require(all(len(w) == depth and w[0]>=2 and sum(w)==2+a+b+c+2*k for w in terms),
            "wrong depth or grading")
    return terms


def reduction(terms, basis):
    out = Counter()
    for word, value in terms.items():
        for label, coef in basis[word].items():
            out[label] += value*coef
    return {k:v for k,v in out.items() if v}


def direct_path(limit, power):
    # a=-u, b=-4u, c=-2u, d=-2u+u^power.
    # Coefficients of 1/[(1+c/j)(1+d/j)], keyed by (u-degree,j-exponent).
    den = Counter()
    for i in range(limit+1):
        for j in range(limit+1-i):
            for t in range(j+1):
                n = i+j+t*(power-1)
                if n<=limit:
                    den[n,i+j] += comb(j,t)*(-1)**t*2**(i+j-t)
    # The non-terminal factor is the original ratio minus one.
    update = den.copy()
    del update[0,0]
    for (n,j),value in den.items():
        update[n+1,j+1] += 5*value
        update[n+2,j+2] += 4*value
    update = {key:v for key,v in update.items() if key[0]<=limit and v}
    prefix=[Counter() for _ in range(limit+1)]
    prefix[0][()] = 1
    answers=[Counter() for _ in range(limit+1)]
    for n,row in enumerate(prefix):
        if not row:
            continue
        for (degree,power_j),c in update.items():
            if n+degree<=limit:
                for w,v in row.items():
                    prefix[n+degree][(power_j,)+w] += c*v
        for (degree,power_j),c in den.items():
            if n+2+degree<=limit:
                for w,v in row.items():
                    answers[n+2+degree][(power_j+2,)+w] += c*v
    return answers


def check():
    limit=10
    basis={}
    paths=(2,5)
    slow={i:direct_path(limit,i) for i in paths}
    fast={i:[Counter() for _ in range(limit+1)] for i in paths}
    count=0
    for w in range(2,limit+1):
        rows,_=sums.build(w)
        basis.update(rows)
        for k in range((w-2)//2+1):
            for a,b,c in weak(w-2-2*k,3):
                spec=(a,b,c,k)
                orig = reduction(construct(*spec), basis)
                x,y,z=sorted([a,b,c], reverse=True)
                short=construct(x,y,z,k)
                require(reduction(short,basis)==orig, ("symmetry",spec))
                if not z:
                    require(all(all(len(item)==1 for item in label) for label in orig),
                            ("face reduces to ordinary values",spec))
                require(z+k+1 <= (w+k+1)//3, ("jet estimate",spec))
                count+=1
                # Substitute C=-2u, D=-2u+u^power, S=-9u+u^power, p=2u^(power+1).
                for power in paths:
                    for i in range(b+1):
                        for j in range(c+1):
                            n=w+(power-1)*(k+i+j)
                            if n>limit:
                                continue
                            coef=(-2)**(a+b-i)*comb(b,i)*(-9)**(c-j)*comb(c,j)*2**k
                            for word,v in short.items():
                                require(len(word)<=(n+1)//3,("path bound",power,n,word))
                                fast[power][n][word] += v*coef
    for power in paths:
        for n in range(2,limit+1):
            require(reduction(slow[power][n],basis)==reduction(fast[power][n],basis),
                    ("path",power,n))
    print("PASS:",count,"jet coefficients through weight",limit,
          "and both deformed paths, including all mixed weights.")
    print("PASS: all three coordinate faces reduce to ordinary zeta products.")
    for w in range(2,1001):
        for k in range((w-2)//2+1):
            bound=k+1+(w-2-2*k)//3
            require(bound==(w+k+1)//3,(w,k))
            for slope in (3,4,6):
                n=w+(slope-2)*k
                ceiling=(n+(1 if slope==3 else 0 if slope==4 else -2))//3
                if k:
                    require(bound<=ceiling,("contact",w,k,slope))
    print("PASS: degree arithmetic through weight 1000.")


if __name__=="__main__":
    check()
