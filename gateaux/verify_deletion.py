"""Rational one-deletion certificates for I=[1,2], d=R=1.

Python 3.10+, standard library only. Imports local verify_correlation.py.
X rows have denominator 10^6, lambda rows have denominator 10^8.
The two finite tuples are not asserted to be optimal over moving nodes.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import sys

if __package__ in ("", None):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import positive_inverse, require, show

WITNESSES = [
    ([1000000, 1091000, 1255134, 1408469, 1573821, 1746967, 1913422, 2000000],
     [7867645050, 16143287138, 15971774413, 14534527282, 12936470917,
      11800042260, 11775590950, 6069918480]),
    ([1000000, 1083252, 1216981, 1351035, 1492459, 1638382, 1789147,
      1930231, 2000000],
     [11764314185, 26726289230, 30234836918, 29688806036, 28242815935,
      26457020013, 24468956330, 23303653580, 11495654906]),
]


def gram_bounds(nodes):
    scale = 10**52
    cutoff = 40
    width = 4*10**12
    fact = [factorial(n) for n in range(cutoff + 2)]
    def entry(x, y):
        return Q(sum(width*scale // ((width + (n*x-m*y)**2)*fact[n]*fact[m])
                     for n in range(1, cutoff+1) for m in range(1, cutoff+1)), scale)
    low = [[entry(x, y) for y in nodes] for x in nodes]
    eta = Q(cutoff**2, scale) + 4*Q(cutoff+2, (cutoff+1)*fact[cutoff+1])
    return low, eta


def shift_inverse(low, shift):
    return positive_inverse([[value + (shift if i == j else 0)
                              for j, value in enumerate(row)]
                             for i, row in enumerate(low)])


def sqroot(x, upper=False):
    require(x >= 0)
    unit = 10**46
    return Q(isqrt((x.numerator*unit**2)//x.denominator)+int(upper), unit)


def quad(g, c):
    return sum(x*sum(u*v for u,v in zip(row,c)) for row,x in zip(g,c))


def certify(nodes, numerators):
    n = len(nodes)
    require(n == len(numerators) and sorted(set(nodes)) == nodes)
    require(10**6 <= nodes[0] and nodes[-1] <= 2*10**6)
    indices = range(n)
    low, eta = gram_bounds(nodes)
    qmin = shift_inverse(low, n*eta)
    qmax = shift_inverse(low, -n*eta)
    max_err = max(qmax[i][i] - qmin[i][i] for i in indices)
    require(max_err >= 0)

    # The lower witness has alternating signs.
    sig = [(-1)**i for i in indices]
    lam = [Q(k, 10**8) for k in numerators]
    require(all(x > 0 and x*x >= qmax[i][i] for i,x in enumerate(lam)))
    L = sum(lam)
    h = [t*x for t,x in zip(sig,lam)]
    bmax = quad(low,h) + eta*L**2 - 1
    cmin = quad(qmin,sig)
    require(0 < cmin < L**2 and bmax > 0)
    witness = 1/(sqroot(bmax,True)*(L+sqroot(L**2-cmin,True)))

    # Upper bound for all choices of signs on exactly these same nodes.
    d = [sqroot(qmin[i][i]) for i in indices]
    Lmin = sum(d)
    abs_upper = [[abs(qmin[i][j])+max_err for j in indices] for i in indices]
    cmax = sum(sum(row) for row in abs_upper)
    rho = min(abs_upper[i][j]/(d[i]*d[j]) for i in indices for j in range(i))
    require(0 <= rho < 1 and Lmin**2 > cmax)
    bound = sqroot((1+rho)/(1-rho),True)/(Lmin+sqroot(Lmin**2-cmax))
    require(0 < witness <= bound < Q(1,1000))
    if n == 8:
        require(witness > Q(7946181,10**10))
    elif n == 9:
        require(witness > Q(3391803,10**10))
    print("m =",n-1," x numerator:",nodes)
    print("lambda numerator:",numerators)
    show("witness lower expression with outward safeguards",witness,witness,14)
    show("all-signs upper expression with outward safeguards",bound,bound,14)
    show("certified interval for this finite tuple",witness,bound,12)


if __name__ == "__main__":
    print("One-deletion problem. [1,2], d=R=1. Denominators 10^6 for x, 10^8 for lambda.")
    for xs, values in WITNESSES:
        certify(xs, values)
    print("Lower endpoints apply to the continuum worst-case gap by the hat extension.")
    print("Upper endpoints apply only to the listed finite node sets, not the continuum.")
