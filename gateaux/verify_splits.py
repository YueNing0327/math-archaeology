"""Moving clusters and split-peak tests. Python 3.10+, integer/rational only."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt, comb
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_deletion import gram_bounds, shift_inverse, sqroot, quad
from verify_groups import (SCALE, adjugate_solve, positive_surd, restrict,
                           deletion_chain, integer_gram)
from verify_correlation import require, show, dot

X = [1000000, 1091000, 1255134, 1408469, 1573821, 1746967, 1913422, 2000000]
MASS = [8937085391, 17630809845, 15820709873, 13458537148, 12183920102,
        11878906492, 13060885842, 7029145307]
MICRO = 10**6
R = range(8)


def up(x, unit=10**15):
    return Q(-((-x*unit)//1), unit)


def upper(label, x):
    show("  "+label, x, x, 13)


def derivative_bounds():
    # W_j is the inward two-point difference. ||W_j-v'_j|| <= 7/(2*10^6).
    st = [MICRO]*7+[-MICRO]
    low, eta = gram_bounds(X + [x + s//MICRO for x, s in zip(X, st)])
    require(eta < Q(1, 10**48))
    g = restrict(low, R)
    q = shift_inverse(g, 8*eta)
    qhi = shift_inverse(g, -8*eta)
    qe = max(qhi[i][i]-q[i][i] for i in R)
    dlo = [sqroot(q[i][i]) for i in R]
    dhi = [up(sqroot(qhi[i][i], True)) for i in R]
    T = [[up(abs(q[i][j])+qe) for j in R] for i in R]
    W = []
    E = []
    A = [[] for i in R]
    err = Q(7, 2*MICRO)
    for j in R:
        t = [st[j]*(low[i][j+8]-low[i][j]) for i in R]
        b = [dot(row, t) for row in q]
        for i in R:
            pad = qe*sum(map(abs,t)) + 2*eta*MICRO*sum(T[i]) + dhi[i]*err
            A[i].append(up(abs(b[i])+pad))
        c = [0]*16
        c[j], c[j+8] = -st[j], st[j]
        def norm(z):
            return sqroot(quad(low, z) + eta*sum(map(abs,z))**2, True)
        W.append(up(norm(c)+err))
        # Bound projection residual with an explicit trial vector in the span.
        for i in R:
            c[i] -= up(b[i])
        E.append(up(norm(c)+err))
    print("Anchor derivative upper bounds x 10^8:", [int(up(v,10**8)*10**8) for v in W])
    print("Projection residual derivative bounds x 10^8:", [int(up(v,10**8)*10**8) for v in E])
    return dlo, dhi, T, W, E, A


def clusters(bounds, radii, any_signs):
    dlo, dhi, T, W, E, A = bounds
    h = [Q(r,MICRO) for r in radii]
    Z = [Q(7,2)*r*r for r in h]
    delta = max(h[j]*E[j]+Z[j] for j in R)
    M = [[up(h[j]*A[i][j]+dhi[i]*Z[j]) for j in R] for i in R]
    col = max(sum(row) for row in zip(*M))
    require(col < 1)
    # Verify a componentwise majorant t >= M(d+t).
    t = dhi
    def iterate(t):
        return [up(dot(row, [x+y for x,y in zip(t,dhi)])) for row in M]
    for _ in range(12):
        t = iterate(t)
    require(all(x >= y for x,y in zip(t,iterate(t))))
    low = [dlo[i]-t[i] for i in R]
    require(min(low) > 0)
    U = [[T[i][j]+t[i]*dhi[j]+t[j]*dhi[i]+t[i]*t[j] for j in R] for i in R]
    C = sum(sum(row) for row in U)
    L = sum(low)
    rho = U[0][-1]/(low[0]*low[-1])
    require(0 <= rho < 1 and C < L*L)
    proj = sqroot((1+rho)/(1-rho), True)/(L+sqroot(L*L-C))
    # At the interval endpoints cloud diameters are h rather than 2h.
    diameter = max((1 if j in (0,7) else 2)*h[j]*(W[j]+7*h[j]) for j in R)
    homogeneous = max(proj, diameter/2)+delta
    total = max(homogeneous, diameter) if any_signs else homogeneous
    print("Radii x 10^6:",radii, " unrestricted signs:", any_signs)
    for name,x in [("max column sum M",col),("max response diameter",diameter),
                   ("max discarded norm",delta),("one per projected cloud",proj),
                   ("overall upper bound",total)]:
        upper(name,x)
    require(total < Q(1,1000))


def split_tests(offsets):
    # Each displaced mass is split equally between two distinct points.
    xs, signs, masses = [], [], []
    for j, (x,m) in enumerate(zip(X,MASS)):
        d = offsets.get(j,0)
        for y in ([x-d,x+d] if d else [x]):
            xs.append(y)
            signs.append((-1)**j)
            masses.append(m if d else 2*m)
    check_target(xs,signs,masses,max(offsets.values()) >= 8000)


def check_target(xs,signs,masses,all_data):
    n = len(xs)
    require(n == len(signs) == len(masses) and min(masses)>0 and all(abs(s)==1 for s in signs))
    require(xs == sorted(set(xs)) and MICRO <= xs[0] < xs[-1] <= 2*MICRO)
    print("Target n =",n, " x 10^6:",xs)
    print("  signed masses (normalize by absolute sum):", [s*m for s,m in zip(signs,masses)])
    low, eta = gram_bounds(xs)
    require(eta < Q(1,10**48))
    H = [[int(low[i][j]*SCALE)*signs[i]*signs[j] for j in range(n)] for i in range(n)]
    require(all(low[i][j]*SCALE == abs(H[i][j]) for i in range(n) for j in range(n)))
    adjugate_solve(H, [[1] for _ in H])   # rounded matrix positive definite
    v = [dot(row,masses) for row in H]
    u = dot(v,masses)
    require(u*10**12 >= 4*SCALE*sum(masses)**2 and max(H[i][i] for i in range(n)) < 4*SCALE)
    base = isqrt(SCALE*u)
    best_low = best_high = Q(100)
    winner = None
    for k in range(1,8):
        checked = feasible = 0
        for J in combinations(range(n),k):
            checked += 1
            b = [v[i] for i in J]
            det, rhs = adjugate_solve(restrict(H,J), [[x,1] for x in b])
            w, z = zip(*rhs)
            e, g, c = u*det-dot(w,b), sum(w), sum(z)
            require(e > 0 and c > 0)
            rad = g*g+c*e
            if not all(positive_surd(c*x-g*y, y, rad) for x,y in zip(w,z)):
                continue
            feasible += 1
            root = isqrt(rad)
            lo = Q(root-g,c*(base+1))
            hi = Q(root+1-g,c*base)
            if hi < best_high:
                winner, best_high = J, hi
            best_low = min(best_low,lo)
        require(checked == comb(n,k))
        print(f"  support size {k}: {feasible}/{checked} positive roots")
    pad = Q(4,10**18)
    require(len(winner) == 7 and 0 < best_low-pad < best_high+pad < Q(1,1000))
    show("  continuous D-D7", best_low-pad, best_high+pad, 14)
    print("  best upper indices (1-based):", tuple(i+1 for i in winner))
    if all_data:
        bound = deletion_chain(integer_gram(xs))
        print("  finite all-data upper bound x 10^15:",bound)


if __name__ == "__main__":
    print("I=[1,2], d=R=1. 8 anchors x 10^6:",X)
    bounds = derivative_bounds()
    clusters(bounds,[800,480,530,560,590,600,600,950],True)
    clusters(bounds,[750]*8,False)
    for offsets in [{3:1,4:2},{1:37,3:110,5:59},{1:360,2:220,4:410,6:505}]:
        split_tests(offsets)
    for ids in [(3,5),(3,4,6),(1,2,4,6)]:
        split_tests({j:8000 for j in ids})
    check_target([1000000,1057223,1177697,1296689,1425562,1558477,1693787,1821442,
                  1944335,2000000], [1,-1]*5,
                 [335871499,824864474,1216218489,1461048252,1462240955,1429870378,
                  1318494558,1010031626,667113298,274246470],True)
