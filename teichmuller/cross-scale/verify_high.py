"""Continuous rational certificates for both endpoints d=0,b in high-scalar.md.

Run: python -B verify_high.py. Only integers and Fraction are used.
The program checks closed cells, not samples. It fails on any unresolved cell.
"""
from fractions import Fraction as Q
from functools import lru_cache

P = Q(131, 10)
GAMMA = Q(121, 131)
BETA = Q(17, 20)
CAP = Q(3, 10)
B_MIN = Q(1, 16)
S_MIN = Q(1, 64)
HALF = Q(1, 2)
B_MAX = Q(71, 100)
CUTOFF = Q(1, 6)
CASES = ((Q(1), B_MIN, HALF, Q(17, 25)),
         (Q(83, 100), HALF, B_MAX, Q(71, 100)))


def require(ok, statement):
    if not ok:
        raise ArithmeticError(statement)


def check_constants():
    require(P > 1 and GAMMA == 1-1/P, "parameters")
    require(1/B_MIN - 3 >= P-1, "small b")
    require((3+P-1)**2 * S_MIN <= 4, "small s")
    require(GAMMA-CAP+B_MAX/4 <= BETA, "small parameter tail")
    require((P-1)*(1-CUTOFF)**13 > 1, "H on the first branch")
    for lam, _, _, cap in CASES:
        require(0 < cap < lam <= 1, "H cap and lambda")
        # max H = gamma-lambda+gamma*lambda*z,
        # where z^(121/10)=lambda/(P-1).
        z_max = (cap-GAMMA+lam)/(GAMMA*lam)
        require(z_max > 0 and z_max**121 >= (lam/(P-1))**10, "global H cap")


@lru_cache(None)
def omega_upper(v):
    u = 1-v
    return GAMMA*(1-10*u**14/(1+9*u))


@lru_cache(None)
def h_bounds(v, lam, cap):
    u = min(v, CUTOFF)
    lower = GAMMA*(1-(1-u)**13*(1-u/10))-lam*u
    upper = min(cap, omega_upper(v)-lam*v) if v <= CUTOFF else cap
    require(0 <= lower <= upper, "H bounds")
    return lower, upper


@lru_cache(None)
def u_lower(s):
    return min(CAP, Q(3, 4)*(1-s)**2)


def paid(c, a, r, lo, hi):
    """c <= a/b + b*r for every b in [lo,hi]."""
    if r*lo*lo >= a:
        return c <= a/lo+lo*r
    if r*hi*hi <= a:
        return c <= a/hi+hi*r
    return c <= 0 or c*c <= 4*a*r


def certify(j, lam, lo, hi, cap):
    # Each node is [s0,s1] x [a0,a1] intersected with s>=S_MIN, a<=s.
    todo = [(Q(0), Q(1), Q(0), Q(1), 0)]
    seen = good = skipped = depth = 0
    while todo:
        sl, sr, al, ar, level = todo.pop()
        seen += 1
        if sr <= S_MIN or al > sr:
            skipped += 1
            continue
        s0, a1 = max(sl, al, S_MIN), min(ar, sr)
        h0 = h_bounds(al, lam, cap)[0]
        h1 = h_bounds(a1, lam, cap)[1]
        base = ((1-s0)*h1 + (3-s0)*a1
                - max(0, s0-a1)*u_lower(sr))
        r = BETA + al/sr + j*(h0+CAP-omega_upper(sr)+lam*al)
        q = max(Q(0), sr+j*hi+h1/lam-1)/4
        if paid(base, al, r, lo, hi) and (
            not q or paid(base+q*(lam*(sr-1)+h1), al, r-j*q*lam, lo, hi)
        ):
            good += 1
            depth = max(depth, level)
            continue
        if level >= 24:
            raise ArithmeticError(("unresolved cell", j, lam, sl, sr, al, ar))
        sm, am = (sl+sr)/2, (al+ar)/2
        for x, y in ((sl, sm), (sm, sr)):
            for z, w in ((al, am), (am, ar)):
                todo.append((x, y, z, w, level+1))
    require(seen == 4*(seen-good-skipped)+1 and good > 0, "quadtree accounting")
    print(f"PASS: d={'b' if j else '0'}, lambda={lam}, b=[{lo},{hi}]: "
          f"{good} certified cells, {skipped} skipped, max depth {depth}", flush=True)


if __name__ == "__main__":
    check_constants()
    print("PASS: small-parameter strips, first branch and global H caps")
    for endpoint in (0, 1):
        for case in CASES:
            certify(endpoint, *case)
