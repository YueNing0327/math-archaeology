"""Exact certificates for the prefix and position inequalities. Python >= 3.9."""
from fractions import Fraction as F
from math import isqrt

g = F(17, 19)


def require(flag):
    if not flag:
        raise ArithmeticError("prefix certificate failed")


def log1p_upper(t):
    z = t / (2 + t)
    return 2 * (sum(z**j / j for j in range(1, 14, 2))
                + z**15 / (15 * (1 - z*z)))


def tangent(t, a, b):
    z = 1 / (1 + t)
    upper = g * (log1p_upper(t) + sum((1 - z**j) / j for j in range(1,9))
                 + (1 - z**8) / 16)
    slope = g * ((1 - z**9) / t + z**9 / 2)
    require(slope <= b and upper - slope*t <= a)


def sqrt_lower(x):
    return F(isqrt((x.numerator * 10**24)//x.denominator), 10**12)


def h_upper(v, p):
    if not v:
        return p - 1
    if p == 10:
        return F(9, 10)*(1-v)*(1-(1-v)**10)/v
    require(p == F(19, 2))
    return g*(1-v)*(1-(1-v)**9*sqrt_lower(1-v))/v


def monotone_intervals(p):
    stack=[(F(0), F(1,2), 0)]
    count=depth=0
    while stack:
        l, r, step = stack.pop()
        u = h_upper(l, p)
        if p == 10:
            ok = (u + F(29,50) + 4)**3 * r <= 108
        else:
            ok = (u * F(20,19) + 3)**2 * r <= 8
        if ok:
            count+=1
            depth=max(depth,step)
        else:
            require(step < 35)
            m=(l+r)/2
            stack.extend([(l,m,step+1),(m,r,step+1)])
    print("p =",p,"intervals =",count,"depth =",depth)


def main():
    tangent(F(6,5), F(44,25), F(19,25))
    tangent(F(31,20), F(2), F(29,50))
    monotone_intervals(10)
    monotone_intervals(F(19,2))
    require(F(343,50)**3 <= 18**3 / F(18))
    require(F(79,990)<F(4,5)**10)
    require(F(11,100)+F(79,100)*F(10,11)*F(4,5)<F(69,100))
    f=F(1,4)
    z=1-f
    slope_upper=g*((1+F(19,2))*z**9*(sqrt_lower(z)+F(1,10**12))-1)
    slope_lower=g*((1+F(19,2))*z**9*sqrt_lower(z)-1)
    value_upper=g*z*(1-z**9*sqrt_lower(z))
    require(slope_upper <= -F(7,25))
    require(value_upper-f*slope_lower <= F(7,10))
    for L in (F(2,5),F(1,2)):
        tangent_phi=4 - sqrt_lower(F(2))*(3-F(27,8)*(L-F(4,9)))
        require(tangent_phi + F(19,40)*(1-L)**2/L <= 3*(L-F(2,5)))
        require(F(277,100)+F(19,20)/L-2*sqrt_lower(2/L) <= F(17,25))
        G=3*(L-F(2,5))
        B=F(7,10)+F(49,200)*L
        require((B-G)**2 <= 4*L*(L-G))
    print("all tangent and endpoint bounds passed")


if __name__ == "__main__":
    main()
