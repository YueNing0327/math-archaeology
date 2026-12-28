"""Exact word checks for ring-depth-cubic.md. Standard library, also -O.

No period fit: compare the direct first variation against a stuffle of a
single zeta with G(0) and the formal derivative of the hypergeometric sum.
"""
from fractions import Fraction as Q
from math import prod

from generate_ring_edge_zeta import stuffle
from verify_ring_edge_shuffle import words, witness


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def hyper(word):
    # Denominator coefficients of 1/[(1-z)(1-(1-v)z)] through v^1:
    # sum_{k=0}^n (1-v)^k. For a non-head part also multiply by 1+vz.
    value, derivative = 1, 0
    for i, k in enumerate(word):
        n = k-2 if i == 0 else k
        c = n+1
        d = -n*(n+1)//2+(n if i > 0 else 0)
        value, derivative = value*c, derivative*c+value*d
    return value, derivative


def direct(word):
    # Coefficient of 2*[eps*u^(N-1)] sum I_j. Evaluate the jump of P,
    # not W, and never split a product of two full sums in this route.
    head = word[0]
    value = -(head+1)*prod(1+k for k in word[1:])
    if len(word) == 1:
        return value+6
    return value+2*(2*word[1]+1)*prod(1+k for k in word[2:])


def check_words(limit):
    count = 0
    for n in range(2, limit+1):
        product_row = {}
        for k in range(2, n-1):
            for tail in words(n-k):
                coefficient, _ = hyper(tail)
                for full, multiplicity in stuffle((k,), tail):
                    require(sum(full) == n and full[0] >= 2, ("bad product", full))
                    product_row[full] = product_row.get(full, 0)+coefficient*multiplicity
        variation = {}
        for word in words(n):
            _, derivative = hyper(word)
            expected = 3*int(len(word) == 1)+product_row.get(word, 0)+derivative
            require(direct(word) == expected, ("cubic derivative", word))
            variation[word] = Q(expected, 2)
            count += 1
        if n == 8:
            require(witness(variation) == Q(-29, 10), "weight-eight sign")
    print(f"PASS: {count} strict words through weight {limit}; D8 = -29/10.")


def check_truncations():
    # Compare the original rational derivative formula through an exact
    # finite cutoff to both sum representations, also checking the shift
    # of one u. These checks need no termwise expansion in u.
    count = 0
    for u in (Q(-2, 5), Q(1, 8), Q(3, 7)):
        base, derivative, a, b, answer, z = 1, 0, 0, 0, 0, Q(1)
        hg, dhg = u*u/(1-u)**2, -u**3/(1-u)**3
        total = 0
        for j in range(1, 25):
            # Head term times the prefix product; its v derivative.
            weight = u*u/(j-u)**2
            h, dh = base*weight, derivative*weight-base*weight*u/(j-u)
            require((h, dh) == (hg, dhg), ("hypergeometric term", j, u))
            total += dh
            # Differentiate the secant-slope recurrence at each step.
            if j == 1:
                offset = -3*u
            answer += -offset/(j*(j-u))+z*z/j-z*z*((j/(j-u))**2-1)/(2*u)
            a += 1/(j*(j-u))
            b += z*z/(j-u)**2
            require(2*u*answer == 3*u*u*a+u**4*a*b+total, ("truncation", j, u))
            step_ratio = j/(j-u)
            offset += u*z*z*(1+step_ratio-2*step_ratio**2)
            z *= step_ratio
            derivative = (derivative+base*(u/j-u/(j-u)))*step_ratio**2
            base *= step_ratio**2
            ratio = (j/(j+1-u))**2
            hg, dhg = ratio*hg, ratio*(dhg+hg*(u/j-u/(j+1-u)))
            count += 1
    print(f"PASS: {count} finite hypergeometric truncations. No period test.")


if __name__ == "__main__":
    check_words(14)
    check_truncations()
