"""Exact checks for ring-edge-high.md (standard library; valid under -O).

The finite moment tests integrate the underlying Airy power series using
the rational initial-slope bounds in verify_ring_edge_response.py. They
compare finite truncations to the proposed moments; they do NOT prove any
estimate at infinity. The remaining tests are exact coefficient checks.
"""
from fractions import Fraction as Q
from math import comb, isqrt

from verify_ring_edge_response import integral_component, require, slope_interval


def half_power_terms(count):
    """Coefficients of r^(-1/2-3j), from 4rK'+2K=K''' for c=1."""
    row = [Q(1, 2)]
    for j in range(1, count):
        power = Q(-1, 2)-3*(j-1)
        row.append(row[-1]*power*(power-1)*(power-2)/(4*(power-3)+2))
    return row


def moment_factor(j):
    return Q(j*(j-1)*(j-2), 4*j+2)


def finite_moments():
    leading, first, second = half_power_terms(3)
    require((leading, first, second) == (Q(1, 2), Q(5, 64), Q(1155, 4096)),
            "kernel tails")
    slope_lo, slope_hi = slope_interval()
    moments = [(-slope_hi, -slope_lo), (-Q(1, 6), -Q(1, 6)), (Q(0), Q(0))]
    for b in (9, 16):
        root = isqrt(b)
        require(root**2 == b, "exact radical")
        ratios = []
        for j in range(3, 6):
            pos_lo, pos_hi = integral_component(1, j, b)
            sub_lo, sub_hi = integral_component(2, j, b)
            base = Q(b**j*root, 2*j+1)+2*first*root**(2*j-5)/(2*j-5)
            lo = pos_lo-slope_hi*sub_hi-base
            hi = pos_hi-slope_lo*sub_lo-base
            require(0 < hi-lo < Q(1, 10**16), "finite integral enclosure")
            lower, upper = (moment_factor(j)*m for m in moments[j-3])
            tail = 2*second/((11-2*j)*root**(11-2*j))
            require(Q(9, 10)*tail < lower-hi <= upper-lo < Q(11, 10)*tail,
                    ("subtracted moment comparison", j, b))
            ratios.append(float(((lower+upper)-(lo+hi))/(2*tail)))
        print(f"b={b:2d}, finite moment deficits / leading tail:", *ratios)


def angular_factors(m, count):
    # Im(omega^k)/Im(omega), computed from omega^2 = omega - 1.
    a, b = 0, 1
    result = []
    for j in range(count):
        a, b = -b, a+b
        result.append(b*(-1)**j*comb(m+j-1, j))
    return result


def kernel_constants():
    # Coefficients of (1+w)^2(1-2w+3w^2).
    poly = [0]*5
    for j, x in enumerate((1, -2, 3)):
        for k, y in enumerate((1, 2, 1)):
            poly[j+k] += x*y
    require(poly == [1, 0, 0, 4, 3], "Mellin subtraction")
    # Both integrals of w^(-1/2) and w^(1/2) over (1+w)^2 are pi/2.
    # Im(omega^(9/2))=-1 cancels the minus from the subtraction.
    coefficient = Q(poly[3]+poly[4], 2)*half_power_terms(2)[1]*4
    angles = angular_factors(2, 6)
    require(angles == [1, 0, -3, 4, 0, -6], "rotation signs")
    for m in (4, 5):
        require(angular_factors(m, 3)[1] == 0, "vanishing first moment")
    # c=2, factor rho out of the integer moments.
    next_coefficient = -angles[3]*4*moment_factor(3)
    beta = {1: Q(1, 2)}
    for m in range(1, 5):
        beta[m+1] = beta[m]*Q(2*m-1, 2*m)
    require((coefficient, next_coefficient) == (Q(35, 32), -Q(48, 7)),
            "pure response")
    require((beta[2], beta[4], beta[5]) == (Q(1, 4), Q(5, 32), Q(35, 256)),
            "half-order beta integrals")
    return coefficient, next_coefficient, beta


def harmonic_sums():
    # Two orders of summing 1/(ab(a+b)) on the finite triangle a+b<=N.
    for n in (2, 3, 9, 33, 101):
        harmonic = [Q(0)]
        for j in range(1, n+1):
            harmonic.append(harmonic[-1]+Q(1, j))
        direct = sum(Q(1, a*b*(a+b)) for a in range(1, n)
                     for b in range(1, n+1-a))
        diagonal = 2*sum(harmonic[j-1]/j**2 for j in range(1, n+1))
        by_first = sum((harmonic[n-j]+harmonic[j]-harmonic[n])/j**2
                       for j in range(1, n+1))
        require(direct == diagonal == by_first, ("harmonic triangle", n))


def collect(z2, z3, star):
    pure, next_pure, beta = kernel_constants()
    # Indices are thirds of powers of q; keep rho factored out at 4,10,13.
    phase = {3: beta[2], 4: -1, 9: pure+z2*beta[4],
             10: next_pure-z2, 12: z3*(2*beta[4]+6*beta[5]), 13: -8*z3}
    scale = Q(2, 3)
    mu = (6*z2-10)/24*scale
    nu = -z3/24*scale**2
    output = [Q(0)]*15
    for j, coeff in phase.items():
        # q = (2/3) Lambda^-1 (1+mu/Lambda^2+nu/Lambda^3+...)^-1.
        power = Q(j, 3)
        weight = scale**(j//3) if j % 3 == 0 else star*scale**((j-4)//3)/3
        for offset, factor in ((0, 1), (6, -power*mu), (9, -power*nu)):
            if j+offset < len(output):
                output[j+offset] -= 3*weight*coeff*factor
    expected = [Q(0)]*15
    expected[3], expected[4] = -Q(1, 2), star
    expected[9] = -(20+z2)/18
    expected[10] = star*(Q(646, 189)+2*z2/9)
    expected[12] = -49*z3/72
    expected[13] = star*194*z3/81
    require(output == expected, ("change of variable", z2, z3, star))


if __name__ == "__main__":
    finite_moments()
    harmonic_sums()
    # The identities are affine separately in zeta(2), zeta(3) and C_*.
    for mask in range(8):
        collect(*(Q((mask >> j) & 1) for j in range(3)))
    print("PASS: 6 finite moments, angular/beta factors, 5 triangles, 8 basis checks.")
