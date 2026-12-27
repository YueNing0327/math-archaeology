"""Rational inequalities in gap-structure.md. No external dependencies."""
from fractions import Fraction as Q
from math import comb, factorial

poly = [Q(-1)] + [Q(1,j*(j+1)) for j in range(1,64)] + [Q(1,64)]
poly[0] += Q(41,51)
poly[4] += Q(41,510)
poly[5] -= Q(451,510)
bern = [sum(poly[j]*Q(comb(i,j),comb(64,j)) for j in range(i+1))
        for i in range(65)]
if not max(bern)<Q(1,6):
    raise ArithmeticError("gap budget")
print("Max Bernstein coefficient:", max(bern), "at", bern.index(max(bern)))
tests = {
    "marginal floor": (Q(1,10)-Q(1,10)**5)/Q(41,51) > Q(3,25),
    "dual root, inner": Q(5,24)**51 < Q(143,1000)**41,
    "dual root, outer": Q(857,1000)**41 > Q(22,25)**51,
    "two-line interval": Q(13,18)**6*Q(3,2)**5>1,
    "log 3 < 1.1": sum(Q(11,10)**j/factorial(j) for j in range(7))>3,
    "log 2 > 2/3, atanh series": 2*(Q(1,3)+Q(1,81))>Q(2,3),
    "two-line entropy": Q(5,6)*(Q(11,10)-Q(2,3)*Q(2,3)) < Q(2,3)*(Q(2,3)+Q(1,6))
}
for label, ok in tests.items():
    if not ok:
        raise ArithmeticError(label)
print("PASS:", len(tests), "exact comparisons and the degree-64 certificate.")
