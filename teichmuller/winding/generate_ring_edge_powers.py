"""Exact coefficients of the two critical-weight branches (ring-edge-powers.md).

Usage: python -B generate_ring_edge_powers.py --order 5
       python -B -O generate_ring_edge_powers.py 6 --json

t = 1/(log(3*n/pi) + gamma), C_star = 3*rho_2(0)*(2/3)**(4/3).
The corrections to 3*n-1 are t*sum a[k] t**k + C_star*t**(4/3)*sum b[k] t**k.
Each coefficient is a rational combination of strict multiple zeta values.
The empty word denotes 1.  No numerical fitting or MZV basis reduction.

The checks certify finite formal identities, not the analytic remainder.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb
import sys

import generate_ring_edge_zeta as edge


ONE = {(): Q(1)}
SCALE = Q(2, 3)


def product(left, right):
    """Stuffle entire convergent MZV words (no distinguished index j)."""
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            for word, count in edge.stuffle(a, b):
                result[word] = result.get(word, 0) + x*y*count
    return {word: c for word, c in result.items() if c}


def check_words(row, weight):
    for word, value in row.items():
        edge.require(not word or (word[0] >= 2 and min(word) >= 1), ("indices", word))
        edge.require(sum(word) <= weight and (weight-sum(word)) % 2 == 0,
                     ("weight or parity", weight, word))
        edge.require(isinstance(value, Q) and value, ("coefficient", word, value))


def harmonic_series_product(a, b, degree):
    """Multiply e-series at the SAME j. Here word[0] is the power of 1/j."""
    result = [{} for _ in range(degree+1)]
    for i in range(degree+1):
        for k in range(degree+1-i):
            edge.collect(result[i+k], edge.multiply(a[i], b[k]))
    return result


def gap_sources(positions, steps, degree):
    """Compute P[r,p] for 0 <= p <= r <= degree (all iterations over j summed).

    [w**p] d^2 / ((1-wq)^2 (1-w(q+d))^2)
        = sum_l (l+1)*binom(p+3,p-l)*q**(p-l)*d**(l+2).
    Here w=e*y, so the e-series of the monomial contributes degree r-p.
    """
    sources = {}
    if degree < 0:
        return sources
    blocks = [harmonic_series_product(steps, steps, degree)]
    for p in range(degree+1):
        if p:
            last = harmonic_series_product(blocks[-1], steps, degree-p)
            blocks = [harmonic_series_product(block, positions, degree-p)
                      for block in blocks]+[last]
        for r in range(p, degree+1):
            row = {}
            for ell, block in enumerate(blocks):
                edge.collect(row, block[r-p], (ell+1)*comb(p+3, p-ell))
            # Sum j^(-s) H_{j-1}(word) over j. No regularization is needed.
            edge.require(all(word[0] >= 2 for word in row), ("source", r, p))
            check_words(row, r+2)
            sources[r, p] = row
    return sources


def mass_and_kernel(order):
    """Return h_l, rational log-mass corrections, and kernel moment ratios."""
    sigma, reciprocal = edge.local_series(order)
    h = {n//2: a for n, power, a in sigma if power == 0}
    # d log M(-A)/de = (2/3)e^(-2) / sigma(0); remove the leading pole.
    log_mass = {n-1: SCALE*a/(n-1) for n, power, a in reciprocal
                if power == 0 and n >= 2}
    ratios = [Q(1)]
    for ell in range(1, order//2+1):
        j = 3*ell
        ratios.append(ratios[-1]*Q(4*j*(j-1)*(j-2), 4*j+2))
    return h, log_mass, ratios


def response(order, sources, h, ratios):
    """Phase = e * F(e) - rho_2(0) * e**(4/3) * G(e)."""
    f = [{} for _ in range(order+1)]
    g = [{} for _ in range(order+1)]

    def contribute(m, offset, row):
        # I_m: the two branches after dropping their A powers.
        for ell in range((order-offset)//2+1):
            k = offset+2*ell
            first = h[ell]/2
            for j in range(1, m):
                first *= (3*ell+Q(1, 2)+j-1)/j
            second = comb(m+3*ell-1, 3*ell)*ratios[ell]
            edge.collect(f[k], row, first)
            edge.collect(g[k], row, second)

    contribute(2, 0, ONE)
    for (r, p), row in sources.items():
        # e**r A**(p-1) I_{4+p} starts two relative orders past I_2.
        contribute(4+p, r+2, row)
    return f, g


def series_power(series, exponent, degree):
    """Raise a unit MZV series to a rational power via F*(F^p)'=p*F'*F^p."""
    edge.require(series[0] == ONE, "series must have constant coefficient one")
    result = [ONE]
    for n in range(1, degree+1):
        row = {}
        for i in range(1, n+1):
            if series[i] and result[n-i]:
                factor = ((exponent+1)*i-n)/n
                edge.collect(row, product(series[i], result[n-i]), factor)
        result.append(row)
    return result


def change_variable(series, shift, leading, phi):
    """Lagrange inversion of x=t*Phi(x), x=(3/2)*e=t*U(t).

    [t^k] U(t)^shift (t*U(t))^j
        = (j+shift)/(k+shift) [x^(k-j)] Phi(x)^(k+shift).
    """
    output = []
    for k in range(len(series)):
        power = series_power(phi, k+shift, k)
        row = {}
        for j in range(k+1):
            factor = leading*SCALE**j*(j+shift)/(k+shift)
            edge.collect(row, product(series[j], power[k-j]), factor)
        check_words(row, k)
        output.append(row)
    return output


def generate(order, *, check=True):
    """Return (a, b), indexed by k=0..order; b excludes C_star."""
    if order < 0:
        raise ValueError("highest index must be nonnegative")
    corrections, positions, steps = edge.generate(max(1, order-1), return_trajectory=True)
    sources = gap_sources(positions, steps, order-2)
    h, log_mass, ratios = mass_and_kernel(order)
    f, g = response(order, sources, h, ratios)
    # 1/x = 1/t + sum_r s_r (2*x/3)^r.  Multiply by x before
    # rearranging: x/t = Phi(x) = 1 - sum_r s_r (2/3)^r x^(r+1).
    phi = [ONE]+[{} for _ in range(order)]
    for r in range(1, order):
        edge.collect(phi[r+1], corrections[r], -SCALE**r)
        edge.collect(phi[r+1], ONE, -log_mass.get(r, Q(0))*SCALE**r)
        check_words(phi[r+1], r+1)
    a = change_variable(f, Q(1), Q(-2), phi)
    b = change_variable(g, Q(4, 3), Q(1), phi)
    if check:
        edge.self_check(corrections, count=max(8, order+1))
        check_known(a, b, log_mass, sources)
        finite_checks(a, b, f, g, corrections, sources, positions, steps)
    return a, b


def check_known(a, b, log_mass, sources):
    """Only the comparison with ring-edge-high.md uses zeta(2,1)=zeta(3)."""
    def merge21(row):
        result = row.copy()
        edge.collect(result, {(3,): Q(1)}, result.pop((2, 1), 0))
        return result

    known_a = [{(): Q(-1, 2)}, {}, {(): Q(-10, 9), (2,): Q(-1, 18)},
               {(3,): Q(-49, 72)}]
    known_b = [ONE, {}, {(): Q(646, 189), (2,): Q(2, 9)}, {(3,): Q(194, 81)}]
    for k in range(min(len(a), 4)):
        edge.require(merge21(a[k]) == known_a[k], ("integer branch", k, a[k]))
        edge.require(merge21(b[k]) == known_b[k], ("fractional branch", k, b[k]))
    for r, value in [(1, Q(-5, 12)), (3, Q(-1105, 576))]:
        if r+1 < len(a):
            edge.require(log_mass[r] == value, ("log mass", r))
    for pair, row in [((0, 0), {(2,): Q(1)}), ((1, 0), {(3,): Q(2)}),
                      ((1, 1), {(3,): Q(6)})]:
        if pair in sources:
            edge.require(merge21(sources[pair]) == row, ("source", pair))


def finite_checks(a, b, f, g, corrections, sources, positions, steps):
    """Substitute strict sums H_M for MZVs; this preserves stuffle products.

    Check sources by squaring a difference of geometric series, and check
    inversion by solving the original recurrence for U coefficient by
    coefficient, independently of the Lagrange inversion and log derivative.
    These tests do not use the infinite identity zeta(2,1)=zeta(3).
    """
    order = len(a)-1
    limit = max(7, order+1)

    @lru_cache(None)
    def harmonic(m, word):
        if not word:
            return Q(1)
        if len(word) > m:
            return Q(0)
        return sum(harmonic(j-1, word[1:])/j**word[0] for j in range(len(word), m+1))

    def evaluate(row):
        return sum((c*harmonic(limit, word) for word, c in row.items()), Q(0))

    def at_j(row, j):
        return sum((c*harmonic(j-1, word[1:])/j**word[0] for word, c in row.items()), Q(0))

    def times(x, y):
        return [sum(x[i]*y[n-i] for i in range(n+1)) for n in range(len(x))]

    temporary = {pair: Q(0) for pair in sources}
    degree = order-2
    if degree >= 0:
        unit = [Q(1)]+[Q(0)]*degree
        for j in range(1, limit+1):
            q = [at_j(row, j) for row in positions[:degree+1]]
            following = [at_j(row, j+1) for row in positions[:degree+1]]
            u, v, differences = unit, unit, []
            for _ in range(degree+1):
                u, v = times(u, q), times(v, following)
                differences.append([y-x for x, y in zip(u, v)])
            edge.require(differences[0] == [at_j(row, j) for row in steps[:degree+1]],
                         ("q_{j+1}-q_j", j))
            for p in range(degree+1):
                for ell in range(p+1):
                    pair = times(differences[ell], differences[p-ell])
                    for r in range(p, degree+1):
                        temporary[r, p] += pair[r-p]
        for key, value in temporary.items():
            edge.require(value == evaluate(sources[key]), ("finite gap series", key))

    # Independent log Ai/Bi correction: odd terms of -2 log(Bi amplitude).
    airy, log_airy, shifts = [Q(1)], [Q(0)], [Q(0)]
    for r in range(1, order):
        airy.append(airy[-1]*Q((6*r-5)*(6*r-1), 24*r))
        log_airy.append(airy[r]-sum(k*log_airy[k]*airy[r-k]
                                     for k in range(1, r))/Q(r))
        value = evaluate(corrections[r]) - (2*log_airy[r] if r % 2 else 0)
        shifts.append(value*SCALE**r)

    # U = 1 - sum_r shifts[r] t^(r+1) U^(r+1).
    # First form the table of ordinary nonnegative integer powers of U.
    table = [[Q(0)]*(order+1) for _ in range(order+1)]
    for row in table:
        row[0] = Q(1)
    for n in range(1, order+1):
        table[1][n] = -sum((shifts[r]*table[r+1][n-r-1] for r in range(1, n)), Q(0))
        for p in range(2, order+1):
            table[p][n] = sum(table[1][i]*table[p-1][n-i] for i in range(n+1))
    z = table[1][:] if order else [Q(1)]
    z[0] -= 1
    powers = [[Q(1)]+[Q(0)]*order]
    for _ in range(order//2):
        powers.append(times(powers[-1], z))
    for output, source, shift, factor in [(a, f, Q(1), -2), (b, g, Q(4, 3), 1)]:
        composed = [Q(0)]*(order+1)
        for k, row in enumerate(source):
            coefficient = factor*SCALE**k*evaluate(row)
            for ell in range((order-k)//2+1):
                for n in range(2*ell, order-k+1):
                    composed[k+n] += coefficient*powers[ell][n]
                coefficient *= (k+shift-ell)/(ell+1)
        expected = [evaluate(row) for row in output]
        edge.require(composed == expected, ("composition", shift))
    harmonic.cache_clear()


def expression(row):
    pieces = []
    for word, value in edge.terms(row):
        sign = (" - " if value < 0 else " + ") if pieces else ("-" if value < 0 else "")
        term = str(abs(value))
        if word:
            term = ("" if term == "1" else term+"*")+"zeta("+",".join(map(str, word))+")"
        pieces.append(sign+term)
    return "".join(pieces) or "0"


def main():
    parser = ArgumentParser(description="Generate the two formal series for critical weights.")
    parser.add_argument("degree", type=int, nargs="?", help="highest index k (default: 5)")
    parser.add_argument("--order", type=int, help="alternative to the positional index")
    parser.add_argument("--json", action="store_true", help="write structured terms to stdout")
    args = parser.parse_args()
    if args.degree is not None and args.order is not None:
        parser.error("choose either a positional index or --order")
    order = args.order if args.order is not None else args.degree
    if order is None:
        order = 5
    if order < 0:
        parser.error("highest index must be nonnegative")
    a, b = generate(order)
    message = (f"PASS: k=0..{order}; exact sources and composition, weights, "
               f"parity, and known coefficients through k={min(order,3)}.")
    formula = "eta_n = 3*n - 1 + sum a[k]*t^(k+1) + C_star*sum b[k]*t^(k+4/3)"
    if args.json:
        print(message, file=sys.stderr)
        data = {"formula": formula, "t": "1/(log(3*n/pi)+gamma)",
                "C_star": "3*rho_2(0)*(2/3)^(4/3)",
                "indices": "n1 > n2 > ... > nr >= 1; empty word = 1"}
        for label, series in (("a", a), ("b", b)):
            data[label] = {
                k: [{"word": word, "factor": str(c)} for word, c in edge.terms(row)]
                for k, row in enumerate(series)}
        print(json.dumps(data, indent=2))
    else:
        print(message)
        print(formula)
        print("t = 1/(log(3*n/pi)+gamma); C_star = 3*rho_2(0)*(2/3)^(4/3)")
        print("Strict descending indices; unreduced words, including zeta(2,1).")
        for k, (first, second) in enumerate(zip(a, b)):
            print(f"a[{k}] = {expression(first)}")
            print(f"b[{k}] = {expression(second)}")


if __name__ == "__main__":
    main()
