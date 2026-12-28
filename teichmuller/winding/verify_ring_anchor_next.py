"""Check the second residual position order. Standard library only.

All triples hold coefficients through z^2, after dividing out the known
powers of z=1/x. Endpoint partials are taken before the step is substituted.
"""
from fractions import Fraction as Q
from math import comb

TAU = Q(3, 2)
ONE = (1, 0, 0)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def scale(a, x):
    return tuple(a*y for y in x)


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def mul(x, y):
    return tuple(sum(x[k]*y[j-k] for k in range(j+1)) for j in range(3))


def power(x, p):
    require(x[0] == 1, "power needs unit series")
    return 1, p*x[1], p*x[2]+Q(p*(p-1), 2)*x[1]**2


def variation(m, w, V):
    b = -Q(1, 4)
    T = w+m
    # R=V*z/(1+(b-V/4)*z), Y-y=h=(1-(1-R)^(3/2))/(tau*V).
    r = V/4-b
    Rz = scale(V, (1, r, r*r))
    R = 0, Rz[0], Rz[1]
    v = add(ONE, scale(-1, R))
    h = mul(scale(1/V, Rz), add(ONE, scale(-Q(1, 4), R), scale(-Q(1, 24), mul(R, R))))
    # h is stored after division by z. Use the symmetric test variation
    # G=(Y-y)^m * (V(y)^T+V(Y)^T)/2, which fixes the first two coefficients.
    # Both partials below are divided by z^(m-1)*V(y)^T.
    z = 0, 1, 0
    first = scale(Q(m, 2), mul(power(h, m-1), add(ONE, power(v, -TAU*T))))
    second = scale(TAU*T*V/2, mul(z, power(h, m)))
    left = add(scale(-1, first), second)
    right = add(first, mul(second, power(v, -TAU*(T+1))))
    # (1/K_yY)/z^2 and K_YY/K_yY, directly from q=1-(1-tau*y)^(2/3).
    inverse = mul(power(scale(1/V, Rz), 2), power(v, Q(1, 2)))
    ratio = add(scale(Q(1, 2), mul(R, power(v, -TAU))),
                scale(-1, power(v, -Q(1, 2))),
                scale(-Q(3, 8), mul(mul(R, R), power(v, -Q(5, 2)))))
    dy = mul(scale(-1, left), inverse)
    db = add(right, scale(-1, mul(left, ratio)))
    require(db[0] == 0, ("momentum cancellation", m, w, V))
    # Output also normalized by V^T; dy starts at m+1, db starts at m.
    require(dy[0] == m, ("first position", m, w, V))
    require(dy[1] == -m*(m+1)*b+(m-1)*TAU*T*V/2, ("single", m, w, V))
    require(db[1] == TAU*T*V, ("first momentum", m, w, V))
    return dy[1], dy[0]*TAU*T*V, -db[1]


def single(word):
    if word.count(1) != 1:
        return 0
    j = word.index(1)
    return (-1)**j*comb(len(word)-1, j)


def order(word, k):
    # For total depth <= 2 only pieces of depth one can contribute twice.
    out = 0
    framed = (0,)+word+(1,)
    for i in range(len(word)-k+1):
        sign = framed[i+k+1]-framed[i]
        out += sign*single(word[i:i+k])*single(word[:i]+word[i+k:])
    return out


def check(m):
    words = [(1,)+(0,)*(m+1), (1, 1)+(0,)*m, (1,)+(0,)*(m-1)+(1, 0)]
    for k in (3, m-1):
        require([order(s, k) for s in words] == [0, -1, -(k-1)], ("order", m, k))
    cuts = [order(s, m-1)-order(s, 3) for s in words]
    for w in (15, 211, 430, 1195):
        for V in (Q(1), Q(2), Q(5, 7)):
            coefs = variation(m, w, V)
            if V == 1:
                require(sum(x*y for x, y in zip(cuts, coefs)) == (m-4)*TAU*(w+m),
                        ("combined", m, w))


if __name__ == "__main__":
    for m in range(4, 132, 2):
        check(m)
    print("PASS: exact physical endpoint variations and all cut positions for m=4,6,...,130.")
