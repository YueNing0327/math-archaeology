"""Independent exact checks of the small examples from the fifth set of notes."""
from itertools import product
from fractions import Fraction as F
from collections import Counter
from math import prod,comb
import json
def test(ok):
    if not ok:raise ArithmeticError('example mismatch')

def colours():
    pairs=['AB','AB','BC','CA']
    soft='BABC CBCA ACBC BACA ABAC BABA ABCB BABA'.split()
    good=lambda row:all(s!=row[i-1] for i,s in enumerate(row))
    hard=[b for b in product(*pairs) if good(b)]
    test(hard and all(''.join(r[:2])=='BA' for r in hard))
    test(all(good(s) for s in soft))
    errors=[]
    for i,p in enumerate(pairs):
        freq=Counter(s[i] for s in soft)
        errors.append(sum(abs(F(freq[c],8)-F(int(c in p),2)) for c in 'ABC')/2)
    test(errors==[F(1,8)]*4)
    return {'hard':list(map(''.join,hard)),'soft_tv':list(map(str,errors))}

def charlier():
    count=0;tests=0; examples=[]
    for n,t in product(range(1,31),range(1,101)):
        # A maximum-coordinate eigenvector bound gives k < t+n+2 sqrt(nt).
        # Use t+n+2 sqrt(nt) <= 2(t+n). No orthogonal polynomial root solver.
        z=[]
        for k in range(2*(t+n)+1):
            a,b=0,1
            for j in range(n):
                a,b=b,(k-t-j)*b-t*j*a
            if b==0:
                term=1;v=0
                for j in range(n+1):
                    v+=term*comb(n,j)*(-t)**(n-j)
                    term*=k-j
                test(v==0)
                z.append(k)
        if n>=3:test(len(z)<=n-2)
        if (n,t) in ((3,3),(4,6)):examples.append([n,t,z])
        for p in [3,5,7,11,13,17,19,23,29]:
            if n//2<p<=n and p*p>4*(n-1):
                test(len(z)<=n+int(p<n)-(p+3)//4)
                tests+=1
        count+=1
    test(examples==[[3,3,[1]],[4,6,[2,9]]])
    test(all((x-x//2-x//3-x//5+x//30) in [0,1] for x in range(30)))
    return dict(cases=count,prime_bounds=tests,examples=examples)

def ranks():
    def u(v):
        a,b,c,d=v
        return a+d,c+d,a,d,a+b,c-a,b-d
    E=[(0,0,1,0),(0,1,0,0),(1,-1,1,-1),(1,0,0,0)]
    D=[(0,1,0,1),(0,0,1,-1),(0,0,0,-1),(1,0,0,1)]
    H=(0,0,0,1)
    trace=lambda x,y: x[0]*y[0]+x[1]*y[2]+x[2]*y[1]+x[3]*y[3]
    test(all(trace(x,y)==int(i==j) for i,x in enumerate(E) for j,y in enumerate(D)))
    def coords(v):
        def tensor(a,b):return [x*y for x in a for y in b]
        r=[1]
        for w in v:r=tensor(r,u(w))
        return r
    weight=lambda a:sum(bool(v) for v in a)
    ans=[]
    for m in [1,2,3]:
        labels=list(product(range(4),repeat=m))
        allI=coords([D[-1]]*m)
        lo=hi=cost=0
        for i in labels:
            w=coords([D[k] for k in i]);lo+=weight(w)
            cost+=weight(coords([E[k] for k in i]))
            c=prod(trace(H,D[k]) for k in i)
            hi+=weight([s-c*t for s,t in zip(w,allI)]) if i!=labels[-1] else weight(allI)
        test(weight(coords([H]*m))==4**m and cost==10**m and lo==19**m and hi==28**m-16**m+7**m)
        ans.append(dict(level=m,input=cost,output_min=lo,output_max=hi))
    return ans

def secants():
    colours=[range(-8,-3),range(-2,3),range(5,10)]
    triples=list(product(*colours))
    pts=[]
    for x,y in product(range(-8,10),range(82)):
        def left(i,j):return (j-i)*(y-(i+j)*x+i*j)>0
        ok=all(left(a,b) and left(b,c) and left(c,a) for a,b,c in triples)
        test(ok==(max(16-6*x,18+7*x)<y<20+x))
        if ok:pts.append([x,y])
    test(pts==[[0,19]])
    return dict(triangles=len(triples),root=pts,integer_sites=18*82)
print(json.dumps(dict(colours=colours(),ranks=ranks(),secants=secants(),charlier=charlier()),indent=2))
