"""Independent scales of the five-hole plate. Python 3.11+, standard library.
Run python -B verify_arithmetic.py alongside verify_multiplier.py.
Positions and input thresholds are rational log coordinates. This checks the
geometric gates and the readout; it is not a discretization of the domain.
"""
from fractions import Fraction as Q
from itertools import product
from math import floor
from verify_multiplier import Geometry, HALF, K, B, solve, require

OPS = ("mul", "div", "add", "sub", "nearest")


def uniform_checks():
    h = 2  # extrema of decreasing envelopes, including the shorter common scale
    q = Q(1, h**128)
    require(10**6*2**17*Q(1, h**119) < Q(1, 10**20), "H^2 Delta")
    require(Q(16, 1) > Q(100, 10**20), "100 Delta < L mu")
    umin = (Q(1,4)-B/2-Q(1,512))/(K-HALF)
    umax = (Q(1,4)-B/2+Q(1,1000))/(K-HALF)
    require(Q(31,2048) < umin < umax < Q(1,64), "first coordinate")
    require(min(B-umax, umin-Q(1,250), Q(1,6)-B) >= Q(1,1024*h*h), "ratios")
    require(B-Q(1,1000)-umax/2 > Q(10,1024)
            and B+Q(1,512)-umin/2 < Q(57,4096) < umin, "first integer")
    require(2*Q(1,512)+K*Q(1,250) < Q(".068")
            and K-HALF-Q(1,4) == Q(61,4), "output")
    require(128/(1-q) < 129 and 288*11000+10240 < 10**6*h*h,
            "Cauchy correction")
    require(4*1024/(1-2*q) < 6144 and 10240/(1-2*q) < 20000,
            "model and baseline")
    require(HALF-8192*h*h*q > Q(1,3), "ordering")
    require((1+Q(1,64))/256 < Q(1,250), "second scale upper margin")
    # 1/4+1/16+(H-1)^2/(16H^2) < 3/8 (1-1/(16 H^2)) iff 16H>11.
    require(16*h > 11, "two-channel perturbations")


def left(H, operation, m):
    c = Q(1,1024*H)
    if operation == "mul":
        return c*m
    if operation == "div":
        return c*(m+Q(1,4*H))
    if operation == "nearest":
        return c*(m+Q(1,4))
    P = 2*(H-1)*H
    return Q(2*H+1,2048*H**3)*(P+m)


def right(H, operation, n):
    c = Q(1,1024*H)
    if operation == "mul":
        return c/(n+Q(1,4*H))
    if operation == "div":
        return c*n/H
    if operation == "nearest":
        return c*n
    P = 2*(H-1)*H
    return Q(2*H+1,2048*H**3)*P/(P+n if operation=="add" else P-n)


def geometry(H, a, v):
    u = (Q(1,4)-B/2-a)/(K-HALF)
    tb = Q(5,6)
    r = tb+B
    base = ((HALF,1),)
    return Geometry(H, (Q(1),Q(7,6),r,r,r),
                    ((),base+((tb,1),),base+((r-u,1),),base+((r-v,-1),),base))


def interpret(H, op, J):
    if op == "div":
        return J//H
    return J-2*(H-1)*H if op in ("add","sub") else J


def verify(H, op, m, n):
    a = left(H,op,m)
    v = right(H,op,n)
    require(Q(1,1024*H**2) <= v <= Q(1,250) and -v/4 <= a <= Q(1,512),
            ("domain", H, op, m,n))
    # The optimizer sees only the radii and signed centers, not m, n or op.
    vector = solve(geometry(H,a,v), general_scale=True)[0]
    J = abs(vector[-1]+vector[0]-1)
    require(abs(a/v-J) <= HALF-Q(1,8*H), "half-grid clearance")
    require(tuple(1-x for x in vector)==(1,1,K,1-K-J,J), "other windings")
    value = interpret(H,op,J)
    expected = {"mul":lambda:m*n, "div":lambda:m//n, "add":lambda:m+n,
                "sub":lambda:m-n, "nearest":lambda:floor(Q(m,n)+HALF)}[op]()
    require(value==expected, (H,op,m,n,value,expected))
    return J,value


def main():
    uniform_checks()
    print("PASS: uniform log-coordinate and tolerance bounds")
    for D in (1,2,9,16,10**6):
        axis = range(D+1) if D<=16 else (0,1,D//2,D-1,D)
        cases = 0
        for op,m,n in product(OPS,axis,axis):
            if n==0 and op in ("div","nearest"):
                continue
            verify(D+1,op,m,n)
            cases += 1
        print(f"PASS: D={D}, {cases} signed geometric gate checks.")
    for op,m,n in (("mul",3,5),("div",8,3),("nearest",8,3),("add",3,5),("sub",3,5)):
        print(op, m,n, "-> (winding, readout)",verify(10,op,m,n))


if __name__ == "__main__":
    main()
