"""Exact tests of the four-parameter obstruction in ring-bridge-barrier.md.

Every polynomial is in S=A+B+C+D, X=-(C+D), R=CD, p=AB-CD.
These are independent: they determine the unordered pairs by their sums
and products. Neither p nor any other parameter is specialized in the
word and residual-word checks. Only the standard library is required.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb

import verify_ring_edge_depth_finite as cuts


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


# Sparse polynomials in the above four generators.
ONE = {(0,0,0,0): 1}
S = {(1,0,0,0): 1}
X = {(0,1,0,0): 1}
R = {(0,0,1,0): 1}
p = {(0,0,0,1): 1}


def add(*terms):
    ans = Counter()
    for t in terms:
        ans.update(t)
    return {k:v for k,v in ans.items() if v}


def scale(a, c):
    return {m:c*x for m,x in a.items() if c*x}


def mul(*terms):
    out = ONE
    for term in terms:
        ans = Counter()
        for (a,b,c,d), value in out.items():
            for (e,f,g,h), factor in term.items():
                ans[a+e,b+f,c+g,d+h] += value*factor
        out = {k:v for k,v in ans.items() if v}
    return out


def value(poly, point):
    a,b,c,d = point
    s,x,r,q = a+b+c+d, -c-d, c*d, a*b-c*d
    return sum(v*s**i*x**j*r**k*q**l for (i,j,k,l),v in poly.items())


# Q_lambda and Q_mu differ by p. Derive the cubic invariants from the
# two centroids rather than from the explicit coefficients of the answer.
ql = add(scale(add(mul(S,S),mul(S,X),mul(X,X)),Fr(1,3)),scale(R,-1),scale(p,-1))
qm = add(ql,p)
qmean = scale(add(ql,qm),Fr(1,2))
lam = scale(add(S,scale(X,-1)),Fr(1,3))
mu = scale(add(scale(S,2),X),Fr(1,3))
l3 = add(mul(lam,lam,lam),scale(mul(ql,lam),-1))
m3 = add(mul(mu,mu,mu),scale(mul(qm,mu),-1))
H = add(l3,m3)
J = add(l3,scale(m3,-1))


def predicted(depth):
    require(H == add(mul(S,R),mul(lam,p)), "cubic sum")
    answer = scale(mul(S,R,p,add(scale(mul(H,qmean),2),mul(p,J))),Fr(2073,32))
    for _ in range(depth-4):
        answer = scale(mul(H,answer),-3)
    return answer


@lru_cache(None)
def geometric(k):
    # [z^k] (1-Xz+Rz^2)^(-1).
    return {(0,k-2*i,i,0): (-1)**i*comb(k-i,i) for i in range(k//2+1)}


@lru_cache(None)
def earlier(k):
    # r_k, coefficient of a selected earlier index k.
    return add(scale(mul(S,geometric(k-1)),-1),mul(p,geometric(k-2)))


@lru_cache(None)
def previous(indices):
    return mul(previous(indices[:-1]),earlier(indices[-1])) if indices else ONE


def monomial_key(word):
    # A time-ordered word begins with 1, ends with 0.
    parts = word.split("1")
    require(parts[0] == "" and len(parts[-1]) > 0, ("non-admissible",word))
    return len(parts[-1])-1, tuple(sorted(len(k)+1 for k in parts[1:-1]))


def evaluate_grouped(groups):
    # The actual word coefficient factors commute; only after doing the
    # noncommutative cuts do we combine identical prefix multisets.
    terms = []
    for (latest_minus_two, others), c in groups.items():
        if c:
            terms.append(scale(mul(geometric(latest_minus_two),previous(others)),c))
    return add(*terms)


def full_reading(table,depth):
    w = 3*depth
    grouped = Counter()
    for idx in range(1 << (w-1),1 << w,2):
        if table[idx]:
            require(idx.bit_count() >= depth, ("depth support",depth,idx))
            grouped[monomial_key(format(idx,"b"))] += table[idx]
    answer = scale(evaluate_grouped(grouped),Fr(1,288))
    require(answer == predicted(depth), ("full polynomial",w))
    require(all(i+j+2*k+2*l == w-2 and l for i,j,k,l in answer),
            ("degree or missing p",w))
    require(value(answer,(0,0,-1,-1)) == -Fr(691,9)*2**(depth-4), "old diagonal")
    require(value(answer,(-1,-4,-2,-2)) == 0, "balanced")
    print("PASS: weight",w,"admissible words",2**(w-2),"terms",len(answer),
          "at (1,2,3,5):",value(answer,(1,2,3,5)))
    return answer


def check_residuals(table,k,max_weight):
    # Keep every residual word separately. Delete k consecutive letters
    # from the original word, multiplying by right minus left neighbour.
    # Rebuilding the formula via string slices avoids the bit shifts in
    # cuts.extend() and never uses MZV relations at the residual weight.
    tested = 0
    for w in range(k+1,max_weight+1):
        m = w-k
        groups = defaultdict(Counter)
        for idx in range(1 << (w-1),1 << w,2):
            word = format(idx,"b")
            key = monomial_key(word)
            framed = "0"+word+"1"
            for i in range(m+1):
                sign = int(framed[i+k+1])-int(framed[i])
                if sign:
                    c = table[int(word[i:i+k],2)]
                    if c:
                        other = word[:i]+word[i+k:]
                        groups[other][key] += sign*c
        require(len(groups) == (0 if m==1 else 2**(m-2)), ("residual count",w,k))
        for word,terms in groups.items():
            require(word[0]=="1" and word[-1]=="0", ("residual word",w,word))
            require(not evaluate_grouped(terms), ("coefficient",k,w,word))
            tested += 1
    print("PASS: D_"+str(k//3),"higher weights",k+1,"through",max_weight,
          "residual words tested separately:",tested)


def check_weight_three():
    # The 2x2 transfer H has row one (1+sum r_i z^i, sum h_i z^i),
    # row two (0,1). In x=z^(-1), P_E and Q_E from the uncorrected
    # weight-three seed have degree 2. Check the factor for the first
    # off-diagonal term directly, without using D_4 or D_5.
    r1,r2,r3 = map(earlier,(1,2,3))
    h2,h3,h4 = map(geometric,(0,1,2))
    diag0 = add(r3,scale(mul(r2,r1),-1))
    diag1 = add(scale(r2,-2),mul(r1,r1))
    diag2 = r1
    pg0 = add(h3,mul(r1,h2))
    pg1 = scale(h2,-2)
    # [x^-1](H P_E-Q_E H)_12 = 0, [x^-2] is the dilation coefficient.
    stationary = add(mul(r1,pg0),mul(r2,pg1),
                     scale(mul(diag1,h2),-1),scale(mul(diag2,h3),-1))
    dilation = add(mul(r2,pg0),mul(r3,pg1),
                   scale(mul(diag0,h2),-1),scale(mul(diag1,h3),-1),
                   scale(mul(diag2,h4),-1))
    require(not stationary and add(dilation,diag0)==scale(H,-3),
            "weight-three multiplier")
    print("PASS: the independent weight-three multiplier is -3H.")


if __name__ == "__main__":
    check_weight_three()
    d4 = cuts.delta()
    d5 = cuts.extend(d4,12)
    f4 = full_reading(d4,4)
    f5 = full_reading(d5,5)
    f6 = full_reading(cuts.extend(d5,15,last=True),6)
    require(f5 == scale(mul(H,f4),-3) and f6 == scale(mul(H,f5),-3),
            "successive multipliers")
    check_residuals(d4,12,18)
    check_residuals(d5,15,18)
