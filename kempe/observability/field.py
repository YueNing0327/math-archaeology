"""A delayed circular heat probe: exact design certificates and numerical cross-checks.

Python 3.11+, standard library only. Run with no arguments for self-tests, or
    python -B kempe/observability/field.py 4 3 1/2
where the inputs are K, the number r of externally supplied linear constraints,
and q=exp(-2*tau). All bounds are for SQUARED response.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import atan2, cos, fsum, pi, sin, sqrt
from random import Random


def analyze(K, r, q):
    """All input-dependent inequalities are evaluated with exact rationals."""
    if not (K >= 1 and 0 <= r <= 2*K and 0 < q <= 1):
        raise ValueError("Need K>=1, 0<=r<=2K and 0<q<=1.")
    q = F(q)
    n = 2*K+1
    m = n-r
    mass = [q**(j*j) for j in range(K+1)]
    groups = [F(0)]*m
    for j in range(-K, K+1):
        groups[j % m] += mass[abs(j)]
    lower = min(groups)
    # Soft certificate: whole shells, independently checked against all ranks.
    k = m//2
    soft = min([sum(groups)/m]+[2*sum(mass[h:])/(m-2*h+1)
                                 for h in range(1,k+1)])
    sorted_eigen = sorted(mass+mass[1:])
    assert soft == min(sum(sorted_eigen[:i])/(i-r) for i in range(r+1,n+1))
    row = dict(K=K, r=r, m=m, groups=groups, grid=lower, soft=soft)
    if r == 0 or m == 1:
        assert lower == soft
        row.update(exact=lower)
        return row
    if q == 1:
        row.update(exact=F(n,m))
        return row
    other = sum((((j+k)//m)**2 * mass[j] for j in range(k+1,K+1)
                 if min(j%m, (-j)%m) != k), F(0))
    margin = (min(2*mass[k]/13, 4*mass[k+1]/17)-other
              if m%2 else mass[k]-4*other)
    row.update(boundary=groups[k], other=other, margin=margin)
    if groups[k] == lower and margin >= 0:
        row.update(exact=lower)
    if q**(2*k-1) <= F(1,6):
        assert groups[k] == lower and margin > 0
        assert soft == (1 if m%2 else 2)*sum(mass[k:])
    return row


def state(K, angle, attenuation):
    """A real Fourier row, not the alias eigenvalue formula."""
    return [1.0]+[sqrt(2)*attenuation**(j*j)*f(j*angle)
                  for j in range(1,K+1) for f in (cos, sin)]


def dot(v, w):
    return fsum(x*y for x, y in zip(v, w, strict=True))


def eigenvalues(matrix):
    """Jacobi rotations, for small independent numerical checks only."""
    a = [row.copy() for row in matrix]
    n = len(a)
    pairs = [(i,j) for i in range(n) for j in range(i)]
    if not pairs:
        return [a[0][0]]
    for _ in range(100*n*n):
        i,j = max(pairs, key=lambda ij: abs(a[ij[0]][ij[1]]))
        if abs(a[i][j]) < 3e-15:
            return sorted((a[i][i] for i in range(n)), reverse=True)
        t = atan2(2*a[i][j], a[j][j]-a[i][i])/2
        c,s = cos(t),sin(t)
        u,v,w = a[i][i],a[i][j],a[j][j]
        a[i][i] = c*c*u-2*s*c*v+s*s*w
        a[j][j] = s*s*u+2*s*c*v+c*c*w
        a[i][j] = a[j][i] = 0
        for h in range(n):
            if h != i and h != j:
                b,d = a[i][h],a[j][h]
                a[h][i] = a[i][h] = c*b-s*d
                a[h][j] = a[j][h] = s*b+c*d
    raise ArithmeticError("Jacobi check did not converge")


def direct(K, q, design):
    # Design tuple: (angle, exp(-(t-tau)), weight).
    rows = [[sqrt(w)*u for u in state(K, x, sqrt(float(q))*later)]
            for x,later,w in design]
    cols = list(zip(*rows))
    return eigenvalues([[dot(u,v) for u in cols] for v in cols])


def check():
    beta = F(1,6)
    leakage = beta*(1+beta**2)/((1-beta)*(1-beta**2)**2)
    assert leakage == F(1332,6125) < F(4,17) < F(1,4)
    cases = [analyze(4,r,F(1,2)) for r in range(9)]
    for result in cases:
        print("K=4 q=1/2 r={r}: m={m} exact={exact} soft={soft}".format(**result))
    ex = cases[3]
    assert ex["exact"] == F(1,256) and ex["soft"] == F(129,32768)
    assert ex["margin"] == F(124,65536)
    assert 2*ex["exact"]/(100*ex["margin"]) == F(32,775)
    assert all(c["exact"] == c["soft"] for c in cases[:3])
    assert all(c["exact"] < c["soft"] for c in cases[3:8])
    # The three specified priors span the kernel at the proposed hexagon.
    for j in range(6):
        row = state(4,2*pi*j/6,sqrt(0.5))
        assert max(abs(row[6]),abs(row[7]-row[3]/64),abs(row[8]+row[4]/64)) < 1e-15
    cold = analyze(4,3,F(99,100))
    assert cold["grid"] == F(99,100)
    assert F(9,6)*F(99,100)**16 > F(127,100)
    uneven = [(2*pi*j/9,1,1/6) for j in range(6)]
    assert direct(4,F(99,100),uneven)[5] > 1.27
    checked = 0
    for K in range(1,17):
        for r in range(1,2*K):
            a = analyze(K,r,F(1,6))
            assert a["margin"] > 0 and a["exact"] == a["grid"]
            assert (a["exact"] == a["soft"]) == (r <= 2)
            checked += 1
    print("Exact strong-delay cases:", checked)
    rng = Random(1876)
    direct_cases = 0
    grid_cases = 0
    max_error = 0.
    for K in range(1,6):
        for q in (F(1,6), F(1,2), F(9,10), F(1)):
            for m in range(2,2*K+2):
                res = analyze(K,2*K+1-m,q)
                origin = rng.uniform(0,2*pi)
                design = [(origin+2*pi*j/m,1,1/m) for j in range(m)]
                lam = direct(K,q,design)
                predicted = sorted(map(float,res["groups"]),reverse=True)
                max_error = max(max_error, *(abs(x-y) for x,y in zip(lam,predicted)))
                assert max_error < 4e-13
                grid_cases += 1
                if "margin" not in res or res["margin"] < 0:
                    continue
                for _ in range(5):
                    rows = [(rng.uniform(0,2*pi), rng.uniform(.91,1), rng.random())
                            for _ in range(m+4)]
                    total = sum(w for _,_,w in rows)
                    design = [(x,a,w/total) for x,a,w in rows]
                    re = sum(w*pow(a,m*m)*cos(m*x) for x,a,w in design)
                    im = sum(w*pow(a,m*m)*sin(m*x) for x,a,w in design)
                    response = direct(K,q,design)[m-1]
                    bound = float(res["boundary"])-float(res["margin"])*(1-sqrt(re*re+im*im))
                    assert response <= bound+4e-13
                    direct_cases += 1
    print(f"Float check of grid spectra: {grid_cases} cases; max absolute error", max_error)
    print("Float checks of off-grid and later designs:",direct_cases)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O; checks use assertions")
    p = ArgumentParser(description=__doc__)
    p.add_argument("inputs", nargs="*", metavar="value")
    args = p.parse_args()
    if not args.inputs:
        check()
        return
    if len(args.inputs) != 3:
        p.error("Provide K r q, e.g. 4 3 1/2")
    K, r, q = args.inputs
    data = analyze(int(K), int(r), F(q))
    for key,value in data.items():
        print(key, value if key != "groups" else ", ".join(map(str,value)))
    if "exact" not in data:
        print("Sufficient condition not met. 'grid' is a lower bound, 'soft' an upper bound.")


if __name__ == "__main__":
    main()
