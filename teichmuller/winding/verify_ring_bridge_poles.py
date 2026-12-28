"""Lie matrices of two and three linear gaps. All computations are exact."""
from math import prod, comb, factorial
from fractions import Fraction as Q
from functools import lru_cache
import verify_ring_edge_depth_finite as cuts
from verify_ring_edge_depth_finite import require

def mul(a,b):
    return tuple(tuple(sum(i*j for i,j in zip(row,col)) for col in zip(*b)) for row in a)

def sub(a,b):
    return tuple(tuple(i-j for i,j in zip(row,col)) for row,col in zip(a,b))

def comm(a,b):
    return sub(mul(a,b),mul(b,a))

def zeros(size):
    return ((0,)*size,)*size

def polynomial(roots):
    p=[1]
    for v in roots:
        p=[i+v*j for i,j in zip(p+[0],[0]+p)]
    return p

def expand(top,bot,last):
    result=[]
    for j in range(last+1):
        result.append((top[j] if j<len(top) else 0)-sum(x*y for x,y in zip(bot[1:],reversed(result))))
    return result

@lru_cache(None)
def elementary(w):
    scale={3:1,5:18,7:16,9:288}[w]
    return tuple((tuple(map(len,format(i,"b").zfill(w).split("1"))),Q(c,scale))
                 for i,c in enumerate(cuts.lifted(w)) if c)

def response(top,bot,w):
    m=len(bot)-1
    R=expand(top,bot,w+m)
    res=[[0]*m for _ in range(m)]
    for column in range(1,m):
        # Column j corresponds to a numerator x^(m-1-j).
        t=expand([0]*(column+1)+[1],bot,w+m)
        diag=[0]*w
        p=[0]*w
        for blocks,coeff in elementary(w):
            b=coeff*prod(R[k+1] for k in blocks[1:-1])
            diag[blocks[0]]+=b*R[blocks[-1]+1]
            p[blocks[0]]+=b*t[blocks[-1]+1]
        flow=[0]+[sum(R[l+i]*p[i]-t[l+i]*diag[i] for i in range(w)) for l in range(1,m+1)]
        require(not flow[1],("stationary",w))
        res[0][column]=p[0]
        for row in range(1,m):
            res[row][column]=sum(x*y for x,y in zip(bot,flow[row+1::-1]))+(diag[0] if column==row else 0)
    return tuple(map(tuple,res))

def scale(x,k):
    return tuple(tuple(v*k for v in row) for row in x)

def four(seeds):
    e,f,g,h=seeds
    a,b=comm(f,e),comm(g,e)
    c=sub(comm(e,h),scale(comm(f,g),3))
    return comm(a,b),comm(a,comm(a,e)),comm(a,c),comm(b,c)


def matrix_checks():
    for slopes in ((1,1),(2,6),(2,7),(3,4)):
        for offsets in ((0,0),(1,2),(3,-2)):
            bottom=polynomial([v-x for v,x in zip(offsets,slopes)])
            top=polynomial(offsets)
            require(all(v==zeros(2) for v in four(
                    [response(top,bottom,w) for w in (3,5,7,9)])),"two gaps")
    for params,expected in (((0,0,-1,-1),(84,Q(205,2))),
                            ((2,6,3,4),(12065760000,14478912000))):
        a,b,c,d=params
        e,f,g=(response(polynomial((-a,-b)),polynomial((c,d)),w) for w in (3,5,7))
        got=(comm(comm(f,e),f)[0][1],comm(comm(g,e),e)[0][1])
        require(got==expected,("weight thirteen",params,got))
        if not a:
            require((e[1][1],f[1][1])==(2,6),"original multipliers")
    print("PASS: weight thirteen, balanced and unshifted pairs.")
    seeds=[response([1],polynomial((-1,-1,-2)),w) for w in (3,5,7,9)]
    e=seeds[0]
    require(e==((0,8,1),(0,16,1),(0,-8,2)), "weight three")
    data=four(seeds)
    require(data[1][0][2]==-3023680,"nineteen")
    for w, seed, numerator, den, steps in (
        (18,data[0],(133976,212908),1,2),
        (20,data[2],(26175080,45570068),9,6),
        (22,data[3],(979994166,1685697955),18,6)):
        require(scale(seed,den)==((0,)+numerator,(0,0,0),(0,0,0)),("seed",w))
        values=[]
        node=seed
        for j in range(steps):
            values.append(node[0][2]*den)
            node=comm(node,e)
        require(all(values),("nonzero",w))
        if w==18:
            require(values[0]>0 and 5*values[1]>13*values[0],w)
        else:
            require(values[-1]<0 and values[-2]<0 and 5*values[-1]<13*values[-2],w)
        require(all(values[i+2]==18*values[i+1]-40*values[i] for i in range(steps-2)),w)
        print("PASS: triple chain",w,"scaled by",den,":",*values)
    return data


def leaders(table,scale,w):
    lam=gam=0
    for i in range(1<<(w-1),1<<w,2):
        if not table[i]:
            continue
        e=[len(j)+1 for j in format(i,"b").split("1")[1:]]
        b=e[-1]
        a=prod(factorial(j) for j in e[:-1])
        c=table[i]
        if b==2 and len(e)>=2:
            lam+=Q(c*e[-2]*factorial(w-1),(e[-2]+1)*a)
        lam-=Q(c*factorial(w-1),factorial(b)*a)
        gam+=Q(c*factorial(w+1)*(b-1),factorial(b+1)*a)
    return Q(lam,scale),Q(gam,scale)


def bracket(x,y,m,k):
    return [a-b for a,b in zip(cuts.insert(x,y,m,k),cuts.insert(y,x,k,m))]


def literal(table,scale,w):
    r=expand([1],polynomial((-1,-1,-2)),w)
    total=0
    for i in range(1<<(w-1),1<<w,2):
        if table[i]:
            word=[len(block)+1 for block in format(i,"b").split("1")[1:]]
            if word[-1]>=3:
                total+=table[i]*r[word[-1]-3]*prod(r[k] for k in word[:-1])
    return Q(total,scale)


def original(data):
    a=cuts.small_bracket(5,3)
    b=cuts.small_bracket(7,3)
    c=cuts.extend(a,8)
    for w,right,den,value,target in (
        (18,b,18*16,(15080156,-343545384),
           (-Q(1103267347862551955,8388608),-Q(2630585974739179015,229582512),
            Q(120770767466889854905,2066242608))),
        (19,c,18*18,(7912293816,-12198777124320),
           (Q(4106608730765509348985,536870912),Q(1179353809089083303721455,1586874322944),
            -Q(806238718047153370374455,198359290368)))):
        table=bracket(a,right,8,w-8)
        require(leaders(table,den,w)==value,("leading constants",w))
        require(tuple(t*288/den for t in cuts.readings(w,table))==target,("physical",w))
        require(literal(table,den,w)==data[w-18][0][2],("literal triple",w))
        print("PASS: raw cuts vs triple response and Airy generators, weight",w,
              "leading constants",*value)


if __name__=="__main__":
    original(matrix_checks())
