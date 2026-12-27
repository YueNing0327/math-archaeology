"""Checks for power.md. Exact polynomial/rational tests vs. floating-point residues."""
import cmath
from fractions import Fraction as F
from math import cos, fsum, pi, sin, sqrt


def product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def subtract(left, right):
    out = list(left) + [0] * max(0, len(right) - len(left))
    for i, b in enumerate(right):
        out[i] -= b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def recurrence(d, initial):
    earlier, current = [initial], [1]
    for _ in range(1, d):
        earlier, current = current, subtract(current, [0, 0] + earlier)
    return current


def evaluate(coefficients, z):
    value = 0
    for a in coefficients[::-1]:
        value = value * z + a
    return value


def circle(u):
    return u / (1 + u*u), (1 - u*u) / (1 + u*u)


def check_exact(d, samples):
    p, q = recurrence(d, 2), recurrence(d, 0)
    assert len(p) == d+1 and len(q) == d-1
    square = subtract(product(p, p), product([1, 0, -4], product(q, q)))
    assert square == [0]*(2*d) + [4]
    for u in samples:
        z, beta = circle(u)
        den = evaluate(p, z)
        assert den > 0 and 4*z*z + beta*beta == 1
        a_next, beta_next = circle(u**d)
        assert z**d == den*a_next
        assert beta*evaluate(q, z) == den*beta_next
        if d == 2:
            assert 2*a_next == 1-beta**2/den == 1/den-1
            for sign in (-1, 1):
                assert sign*beta_next == 1-(1-sign*beta)**2/(2*den)
    return p[-1]


def arrow(d, leading, use_beta, sign):
    """The residue in the 1-z/p convention is -numerator/(p P'(p)).
    Use the trigonometric derivative, not an ill-conditioned evaluation of P'.
    """
    constant = 0 if use_beta else sign / leading
    entries = []
    for j in range(d):
        theta = (2*j+1)*pi/(2*d)
        pole = 1/(2*cos(theta))
        assert abs(pole) > 0.5
        r = 0 if use_beta else sign*(-1)**j*pole*sin(theta)/d
        s = sign/d if use_beta else 0
        height = sqrt(4*pole*pole - 1)
        root = cmath.sqrt(-complex(r, s*height))
        a, b = root.real, root.imag/height
        entries.append((pole, a, b))
    return constant, entries


def schur(constant, entries, z, beta):
    terms = [constant]
    for pole, a, b in entries:
        pivot = 1-z/pole
        assert pivot > 0
        terms.extend([4*pole*b*b*(pole+z), -(a+b*beta)**2 / pivot])
    return fsum(terms)


def main():
    samples = [F(j, 8) for j in range(-24, 25)]
    degrees = (2, 4, 6, 8, 10, 12, 16, 20, 24, 32)
    maximum_error = 0
    for d in degrees:
        leading = check_exact(d, samples)
        for use_beta in (False, True):
            for sign in (-1, 1):
                constant, entries = arrow(d, leading, use_beta, sign)
                for u in samples:
                    z, beta = circle(u)
                    value = schur(constant, entries, float(z), float(beta))
                    target = sign * circle(u**d)[int(use_beta)]
                    error = abs(value - float(target))
                    assert error < 1e-10, (d, u, value, float(target))
                    maximum_error = max(maximum_error, error)
    count = len(degrees)*len(samples)
    print(f"Exact: {len(degrees)} polynomial identities; {count} rational transfers.")
    print(f"Floating point: {4*count} arrow evaluations; max error {maximum_error:.3g}.")


if __name__ == "__main__":
    main()
