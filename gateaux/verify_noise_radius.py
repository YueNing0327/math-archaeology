"""Primal/dual certificate for the swapped nine-point data at spacing 1/64.

Python 3.9+, standard library. Run with python -I verify_noise_radius.py.
Only imports the local geometric-tail Gram bounds and rational linear algebra
from verify_correlation.py. No floating point, optimizer or network.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

# Isolated mode omits the directory containing this script.
if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_correlation import (dot, energy_bounds, gram_bounds, matrix_times,
                                positive_inverse, require, show)

ENERGY = 10**13
SIGNS = (-1, 1, -1, 1, -1, 1, -1, 1, -1)


def mass(v):
    return sum(map(abs, v))


def shifted(values, epsilon):
    return [y - epsilon*s for y, s in zip(values, SIGNS)]


def radius_certificate(low, err, z, inv):
    """Find a rational vector, then certify it without trusting the search."""
    # The candidate is obtained by bisecting a rational quadratic.
    p, q = matrix_times(inv, z), matrix_times(inv, SIGNS)
    a, b, c = dot(z, p), dot(z, q), dot(SIGNS, q)

    def nominal_energy(eps):
        return a - 2*b*eps + c*eps**2

    left, right = Q(0), Q(1, 400)
    require(nominal_energy(left) > ENERGY > nominal_energy(right))
    for _ in range(140):
        middle = (left + right) / 2
        if nominal_energy(middle) > ENERGY:
            left = middle
        else:
            right = middle

    scale = 10**32
    floor = left*scale // 1
    lo, hi = Q(floor, scale), Q(floor+1, scale)
    # Shift slightly inside the feasible side, then round the vector.
    trial = (right + hi) / 2
    unit = 10**38
    numerators = [round(unit*(u-trial*v)) for u, v in zip(p, q)]
    coeff = [Q(n, unit) for n in numerators]

    # Standalone certificate. Here only low, err, z, coeff and lo,hi matter.
    norm1 = mass(coeff)
    prediction = matrix_times(low, coeff)
    cost_hi = dot(coeff, prediction) + err*norm1**2
    residual_hi = max(abs(y-b) for y, b in zip(z, prediction)) + err*(1+norm1)
    signal_lo = dot(coeff, z) - (lo+err)*norm1
    require(0 < cost_hi < ENERGY and residual_hi < hi)
    require(signal_lo > 0 and signal_lo**2 > ENERGY*cost_hi)
    print("Primal and dual use the SAME vector: integers below divided by 10^38.")
    for i, n in enumerate(numerators):
        print(f"  [{i}] {n}")
    show("D (strict interior)", lo, hi, 32)
    show("energy budget minus certified cost upper", ENERGY-cost_hi,
         ENERGY-cost_hi, 22)
    show("upper radius minus certified residual upper", hi-residual_hi,
         hi-residual_hi, 37)
    gap = signal_lo**2 / cost_hi - ENERGY
    show("dual energy excess at lower radius, lower bound", gap, gap, 22)
    return lo, hi


def active_regime(low, err, z, inv):
    """Bound every coordinate of G^{-1} y and G^{-1} s via a Neumann estimate."""
    inv_norm = max(mass(row) for row in inv)
    perturb = len(z)*err*inv_norm
    require(perturb < 1)
    p, q = matrix_times(inv, z), matrix_times(inv, SIGNS)

    def error(v, data_err):
        return (inv_norm*data_err + perturb*max(map(abs, v))) / (1-perturb)

    ep, eq = error(p, err), error(q, 0)
    ratios = []
    for s, pi, qi in zip(SIGNS, p, q):
        require(pi*s > ep and qi*s > eq)
        ratios.append(((pi*s-ep)/(qi*s+eq), (pi*s+ep)/(qi*s-eq)))
    require(ratios[0][1] < min(pair[0] for pair in ratios[1:]))
    require(ratios[0][0] > Q(1, 400))
    print("Sign pattern of G^-1(y-epsilon*s) up to the first breakpoint:", SIGNS)
    show("first breakpoint (index 0)", *ratios[0], 21)
    show("A", *energy_bounds(low, err, z, range(9))[:2], 12)
    show("B", dot(SIGNS, p)-9*ep, dot(SIGNS, p)+9*ep, 9)
    show("C", dot(SIGNS, q)-9*eq, dot(SIGNS, q)+9*eq, 8)
    for epsilon in (Q(1,1000), Q(1,400)):
        lo, hi, _ = energy_bounds(low, err, shifted(z, epsilon), range(9))
        show(f"minimum energy at epsilon {epsilon}", lo, hi, 12)
        if epsilon == Q(1,1000):
            require(lo > ENERGY)
        else:
            require(hi < 7*10**11)
    return ratios[0][0]


def main():
    low, err = gram_bounds(64, nmax=44, scale=10**65)
    z = low[0].copy()
    z[4], z[5] = z[5], z[4]
    inv = positive_inverse(low)
    print("Energy budget 10^13. x_i=1+i/64, indices 0..8, swap 4 and 5.")
    print("N=44; term rounding down in units 10^-65; infinite tail included.")
    records = [(group, *energy_bounds(low, err, z, group)[:2])
               for group in combinations(range(9), 8)]
    worst = max(records, key=lambda r: r[1])
    require(worst[1] > max(r[2] for r in records if r[0] != worst[0]))
    require(7*10**11 < worst[1] <= worst[2] < ENERGY)
    print("Eight-point exact fits: 9/9. Hardest subset omits index",
          (set(range(9)) - set(worst[0])).pop())
    show("maximum eight-point energy", worst[1], worst[2], 12)
    first = active_regime(low, err, z, inv)
    lo, hi = radius_certificate(low, err, z, inv)
    require(0 < lo < hi < first and hi-lo == Q(1, 10**32))
    print("Certified radius interval width 10^-32. All checks passed.")


if __name__ == "__main__":
    main()
