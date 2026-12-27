"""Exact checks for long-cycle.md. Run: python -B long_cycle.py"""
from fractions import Fraction as Q
from math import comb


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def decimal_lower(value, places=8):
    if value < 0:
        raise ArithmeticError("negative gap")
    scale = 10**places
    scaled = (value*scale)//1
    return f"{scaled//scale}.{scaled%scale:0{places}d}"


def verify_witness(n, p, alpha, ratio):
    m = n-1
    beta = [None, alpha]+[alpha*ratio**(j-1)/2 for j in range(2, m+1)]
    require(all(0 < z <= 1 for z in beta[1:]), "bad terrace width")
    require(beta[1] < 1, "first side must avoid the origin")
    loss = Q(p-1, p)*(1-alpha)*(1-(1-alpha)**p)/alpha
    price = (2*beta[2]/alpha + sum(beta[j+1]/beta[j] for j in range(2, m))
             + 2/beta[m] - (m+1))
    margin = loss-price
    require(margin > 0, "strict limiting margin required")
    print(f"n={n}, p={p}, alpha={alpha}, q={ratio}, last={beta[m]}, "
          f"limiting margin >= {decimal_lower(margin)}")


def check_five():
    # log(2) > 56/81 from 2*atanh(1/3). The remaining log series is positive.
    degree = 96
    coefficients = [Q(56, 81)] + [
        Q(1, k)-(Q(4, 5) if k <= 5 else 0) for k in range(1, degree+1)]
    bernstein = [sum(coefficients[k]*Q(comb(i, k), comb(degree, k))
                     for k in range(i+1)) for i in range(degree+1)]
    minimum = min(bernstein)
    require(minimum > Q(11, 1000), "failed p=5 exclusion")
    print("p=5: gap above h_5 from the logarithmic obstruction >=",
          decimal_lower(minimum))


if __name__ == "__main__":
    verify_witness(4, 16, Q(1, 18), Q(4))
    verify_witness(5, 10, Q(1, 10), Q(5, 2))
    verify_witness(6, 8, Q(1, 9), Q(2))
    verify_witness(12, 6, Q(1, 9), Q(4, 3))
    check_five()
    print("PASS. These are existence tests, not sharp phase boundaries.")
