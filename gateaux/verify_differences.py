"""Nine-node tangent and Fourier certificates. Python 3.10+, standard library.

Two references for the global constants: rank-6/7 width and the two-change
separator. See the accompanying note for which parts use these inputs.
"""
from fractions import Fraction as Q
from math import factorial, isqrt, comb
from operator import mul
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_groups import integer_gram, tangent_margins, require, show, Bounds, restrict

G = 200000
U = 10**12
STEP = 8
NX = 64
NY = 24
N = 18
ANCHORS = {
    7: (102730, 121690, 149350, 177660, 197190),
    8: (101900, 115690, 137430, 161655, 183935, 198050),
}


def ceildiv(a, b):
    return -(-a//b)


def sqrt_upper(x):
    return Q(1+isqrt((x.numerator*U*U)//x.denominator), U)


def fixed_factor(num, den):
    """Outward U/sqrt(1+(num/den)^2)."""
    return 1+isqrt(U**2 * den**2 // (den**2+num**2))


def interval_factors(j, cells, squared):
    """Upper factors throughout each closed cell, w=j/STEP fixed."""
    den = STEP*cells
    rows = []
    for i in range(cells):
        row = []
        for k in range(1, N+1):
            left = j*cells + STEP*k*(cells+i)
            near = max(left, -left-STEP*k, 0)
            if squared:
                row.append(ceildiv(U*den**2, den**2+near**2))
            else:
                row.append(fixed_factor(near, den))
        rows.append(row)
    return rows


def product_limit(anchors, i):
    """Absolute Bernstein envelope of prod(x-anchor) on x-cell i."""
    coeff = [1]
    for a in anchors:
        lo = (NX+i)*G-2*a*NX
        hi = lo+G
        coeff = [v*lo+w*hi for v,w in zip(coeff+[0], [0]+coeff)]
    n = len(anchors)
    return max(Q(abs(z), comb(n,k)*(NX*G)**n) for k,z in enumerate(coeff))


def divided_bound(d):
    anchors = ANCHORS[d]
    require(len(anchors) == d-2)
    totals = [[0]*NY for _ in range(NX)]
    for j in range(-48*STEP, 16*STEP+1):
        fixed = []
        for k in range(1, N+1):
            b = ceildiv(U*k**d, factorial(k))
            for a in anchors:
                factor = fixed_factor(j*G + 2*k*a*STEP, G*STEP)
                b = ceildiv(b*factor, U)
            fixed.append(b)
        ys = interval_factors(j, NY, True)
        for i, row in enumerate(interval_factors(j, NX, False)):
            left = list(map(mul, fixed, row))
            for r, right in enumerate(ys):
                totals[i][r] += sum(map(mul, left, right))**2

    # Each summand of the squared integrand has log'' >= -2(d+1).
    # Exponential inflation <= 1/(1-u), u=(d+1)/(4 STEP^2).
    growth = 1/(1-Q(d+1, 4*STEP**2))
    pi_lower = Q(314,100)
    mass = sum(Q(k**d, factorial(k)) for k in range(1,N+1))
    tails = mass**2*sum(Q(1,(2*d+1)*j**(2*d+1)) for j in [48-2*N,16])
    atom_tail = Q((N+1)**d, factorial(N+1))
    ratio = (Q(N+2,N+1)**d)/(N+2)
    require(ratio < 1)
    atom_tail /= 1-ratio

    vals = []
    for i, row in enumerate(totals):
        integral = (growth*Q(max(row),STEP*U**6)+tails)/pi_lower
        vals.append(product_limit(anchors,i)*(sqrt_upper(integral)+atom_tail))
    high = max(vals)
    show(f"degree={d} interpolation upper estimate", high, high, 10)
    return high


def universal():
    # Inputs from the separate continuous separator and width certificates.
    c = Q(1,5)
    widths = {7: Q(2838567804,10**12), 8: Q(1268626282,10**12)}
    total = Q()
    for d in (7,8):
        E = divided_bound(d)
        require(E < c)
        cost = widths[d]*sqrt_upper(E*E/(c*c-E*E))*Q(10,33)
        show(f"  cost upper estimate for {d+1} to {d}", cost, cost, 13)
        total += cost
    require(total < Q(1,1000))
    show("sum, at most two sign changes", total, total, 13)
    cutoff = Q(22,100)
    bound = sum(widths.values())*sqrt_upper((1-cutoff)/(1+cutoff))*Q(10,33)
    require(bound < Q(1,1000))
    show("angle condition, at least two same-sign edges", bound, bound, 13)


def examples():
    cases = [
        ([0, 43, 110, 169, 232, 288, 314, 368, 400],
         [1,-1,1,-1,1,-1,-1,1,-1],
         [6838869124,14885770712,15718429105,14937352393,14388622929,
          8920184605,4033947196,13057403821,7219420115]),
        ([0, 35, 92, 152, 212, 288, 355, 369, 400],
         [1,-1,1,-1,1,-1,1,1,-1],
         [9413687144,20118994317,18580214877,14759106057,11771934910,
          9612692844,5774391992,4459047523,5509930336]),
        ([0, 34, 88, 143, 199, 264, 328, 375, 400],
         [1,-1,1,-1,1,-1,1,-1,1],
         [7376289253,17074006366,18323271926,15790269211,12798149659,
          10923138498,10001577587,6213297499,1500000000]),
    ]
    for i,(order, signs, masses) in enumerate(cases,1):
        nodes = [10**6+2500*j for j in order]
        print(f"Example {i}, nodes = 1 + index/400:", order)
        print("  signs:", signs, "masses:", masses)
        if i == 1:
            require(25*min(masses) >= sum(masses))
            require(min(b-a for a,b in zip(order,order[1:])) >= 26)
        matrix = integer_gram(nodes)
        m = tangent_margins(matrix, signs, masses)
        require(m[7] > Q((721,738,556)[i-1],10**6))
        minors = [restrict(matrix, [j for j in range(9) if j != i])
                  for i in range(9)]
        rho = max(Bounds(a).negative for a in [matrix]+minors)
        require(rho < -Q(22,100))
        show("  largest adjacent correlation upper estimate", rho, rho, 10)


if __name__ == "__main__":
    universal()
    examples()
