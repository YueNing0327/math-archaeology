"""Exact checks for ten-compression.md; no external packages or floating point."""
from fractions import Fraction as Q


C_MIN, C_MAX, D = Q(".6931"), Q(".6932"), Q(".173")
M, KAPPA, LAMBDA = Q(".431"), Q("1.58"), Q("3.125")
K = (1-KAPPA*M)/LAMBDA
SHIFT = Q(".10")
PIECES = 64


def lower_curvature(u):
    w = u+D
    return max(Q(0), (K*(1+w)**2+(1+2*w)*M-1)/w**2)


def constants():
    # log(2) = 2 atanh(1/3), five terms and a geometric tail.
    z = Q(1, 3)
    low = 2*sum(z**(2*j+1)/(2*j+1) for j in range(5))
    high = low+2*z**11/(11*(1-z*z))
    assert 0 < D < C_MIN < low < high < C_MAX < 1
    assert 0 < SHIFT < 1 and 0 < KAPPA*M < 1 and K == Q(".1020864")
    w = C_MAX+D
    # At least one cell inside: derivative in the extra slope m is positive.
    assert KAPPA*(1+w) < LAMBDA
    # Both inside: P_* is increasing.  Both outside: m+Q(m) <= M+K.
    assert 1-(M+K)*(1+w) > 0 and M+K < 1
    # One inside, one outside.
    assert K < lower_curvature(C_MAX) < Q(".711")
    assert (Q(".711")-K)*w < M+K
    assert (1+w)*(M+K) < Q(".995")


def verify():
    constants()
    mass = outer = inner = Q(0)
    step = C_MAX/PIECES
    for j in range(1, PIECES+1):
        lo, hi = (j-1)*step, j*step
        curvature = lower_curvature(hi)
        assert 0 <= lower_curvature(lo) <= curvature < Q(".711")
        # Integrate the two linear factors times constant curvature exactly.
        mid = (lo+hi)/2
        mass += step*curvature
        outer += step*curvature*(C_MAX-mid)
        inner += step*curvature*(D+mid)
    assert inner+outer == (C_MAX+D)*mass
    assert Q(".24847464") < mass < Q(".24847465")
    assert Q(".04620423") < outer < Q(".04620424")
    assert Q(".16902450") < inner < Q(".16902451")
    initial = mass-SHIFT
    assert initial > 0
    assert outer < (C_MIN+D)*initial < (C_MAX+D)*initial < inner
    cost = 2*C_MAX*inner/D
    assert cost < Q("1.354541") < Q("1.355") < Q("1.38")
    print("PASS: 64 exact curvature pieces, all cell types and prefix switches")
    for name, value in (("mass", mass), ("outer", outer), ("inner", inner),
                        ("cost with c_max", cost)):
        print(name, "in units of 1e-12:", value*10**12//1, -((-value*10**12)//1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    verify()
