"""Classify a periodic derivative sign word; Python 3.10+, standard library.

python -I -B -X utf8 sign_cost.py '++++----'
No input: run the finite cross-checks. The critical ratio is exact (in terms of pi).
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from periodic_sign_angles import admissible, construct, order_support, verify


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def divide(f, g):
    """Monic integer polynomial division, constant coefficient first."""
    verify(g and g[-1] == 1, "monic")
    f = trim(list(f))
    q = [0] * max(0, len(f)-len(g)+1)
    while len(f) >= len(g):
        index = len(f)-len(g)
        value = f[-1]
        q[index] = value
        for i, c in enumerate(g):
            f[i+index] -= value*c
        trim(f)
    return q, f


@lru_cache(None)
def cyclotomic(d):
    f = [-1]+[0]*(d-1)+[1]
    for e in range(1, d):
        if d % e == 0:
            f, remainder = divide(f, cyclotomic(e))
            verify(not remainder, "polynomial identity")
    return tuple(f)


def classify(word):
    n = len(word)
    verify(n > 0 and set(word) <= {-1, 1}, "expected a nonempty sign word")
    orders = {d for d in range(1,n+1)
              if n % d == 0 and divide(word,cyclotomic(d))[1]}
    # Look at each grid angle directly. The unit circle is 2*pi.
    distances = [min(2*j, abs(2*j-n), 2*n-2*j)
                 for j in range(n) if n//gcd(n,j) in orders]
    delta = min(distances)
    if not delta:
        return 0, orders
    verify(n % delta == 0 and admissible(n//delta), "forbidden angle")
    return n//delta, orders


def atan_bounds(n):
    z = Q(1,n)
    partial = sum((-1)**j * z**(2*j+1)/(2*j+1) for j in range(24))
    return partial, partial+z**49/49


def pi_bounds():
    lo, hi = atan_bounds(5)
    a, b = atan_bounds(239)
    return 16*lo-4*b,16*hi-4*a


def cos_bounds(x):
    verify(0 < x < 1, "angle out of range")
    partial, term = Q(1), Q(1)
    for j in range(1,14):
        term *= -x*x/((2*j-1)*(2*j))
        partial += term
    return partial, partial-term*x*x/(27*28)


def cost(r):
    if r == 0:
        return '2',Q(2),Q(2)
    if r == 2:
        return '1',Q(1),Q(1)
    verify(r >= 4, "angle too large")
    lo,hi = pi_bounds()
    return f"2*cos(pi/{r})",2*cos_bounds(hi/r)[0],2*cos_bounds(lo/r)[1]


def report(word):
    r, orders = classify(word)
    label, lo, hi = cost(r)
    verify(0 < lo <= hi and hi-lo < Q(1,10**21), "cost enclosure")
    print("".join("+" if s==1 else "-" for s in word), "orders", sorted(orders))
    print("  J/d =", label, "; enclosure x1e12:", lo*10**12//1, -(-hi*10**12//1))
    print("  width at d0 on [1,2], best analytic-interior target x1e12:",
          (2*10**12)//hi, -((-2*10**12)//lo))


def tests():
    count = 0
    for n in range(1, 15):
        for word in product((1,-1), repeat=n):
            r, actual = classify(word)
            expected = order_support(word)
            verify(actual==expected, (word,"support"))
            folded = {e//gcd(2,e) for e in expected}
            verify(r == (0 if 1 in folded else max(folded)), (word,"angle"))
            count += 1
    print("Exhaustive cyclotomic / energy comparison:", count, "words, lengths 1..14")
    count = 0
    for r in range(2, 257):
        if admissible(r):
            verify(classify(construct(r))[0] == r, ("construction",r))
            count += 1
    print("Checked constructors through denominator 256:", count)
    # Three rational functions at the endpoint; y = nd(x-2).
    for q in (0, 2, 4):
        seq = []
        for k in range(257):
            if not q:
                x = int(k==0)+(seq[k-1] if k else 0)
            else:
                x = int(k<q)-(seq[k-q] if k>=q else 0)
            seq.append(x)
            verify(x == (1 if not q else (-1)**(k//q)), ("jet",q,k))
        report(seq[:2*q or 1])
    print("Checked 257 coefficients of each of the three rational profiles.")
    for q in (6,8,9,10):
        report(construct(q))
    verify(1 < cost(4)[1] <= cost(4)[2] < Q(3,2) < cost(6)[1], "gap")
    print("No cost J/d strictly between 1 and sqrt(2), or between sqrt(2) and sqrt(3).")


if __name__ == '__main__':
    if len(sys.argv) == 1:
        tests()
    else:
        word = sys.argv[1]
        if len(sys.argv) != 2 or not word or set(word)-set("+-"):
            raise SystemExit("Give one period in + and - characters, or no arguments for tests.")
        report([1 if x=="+" else -1 for x in word])
