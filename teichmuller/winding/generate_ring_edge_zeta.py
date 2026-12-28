"""Generate the strict multiple-zeta coefficients of the sparse edge.

Usage: python -B generate_ring_edge_zeta.py --order 6
       python -B -O generate_ring_edge_zeta.py 5 --json

A word (p, s1, ..., sr) denotes j**(-p) H_{j-1}(s1, ..., sr).
H_m sums over m >= n1 > ... > nr >= 1.  Once p >= 2 the sum over
j = 1, 2, ... is exactly zeta(p, s1, ..., sr).  We keep the words,
rather than reducing MZVs to a basis.  All coefficients are rational.

This generates the formal power corrections to -log(eta M_c(-A))-gamma
in e=A**(-3/2).  It does not add the Airy log-mass corrections needed
to expand (2/3) A**(3/2), or prove the asymptotic remainder estimates.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import comb
import sys


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


ONE = {(0,): Q(1)}


@lru_cache(None)
def stuffle(left, right):
    """Product of strict harmonic words, including all equal-index terms."""
    if not left or not right:
        return ((left or right, 1),)
    result = Counter()
    for head, a, b in ((left[0], left[1:], right),
                       (right[0], left, right[1:]),
                       (left[0]+right[0], left[1:], right[1:])):
        for tail, count in stuffle(a, b):
            result[(head,)+tail] += count
    return tuple(result.items())


def collect(target, source, factor=1):
    """Add a scaled expression to a separate accumulator."""
    for word, coefficient in source.items():
        value = target.get(word, 0) + factor*coefficient
        if value:
            target[word] = value
        else:
            target.pop(word, None)


def multiply(left, right):
    result = {}
    for (p, *a), x in left.items():
        for (r, *b), y in right.items():
            coefficient = x*y
            for word, multiplicity in stuffle(tuple(a), tuple(b)):
                key = (p+r,)+word
                result[key] = result.get(key, 0) + multiplicity*coefficient
    return {word: c for word, c in result.items() if c}


def over_j(row):
    return {(power+1, *indices): c for (power, *indices), c in row.items()}


def prefix(row):
    """Sum over 1 <= k < j by moving k's power into the strict word."""
    require(all(word[0] >= 1 for word in row), ("unsummable prefix", row))
    return {(0,)+word: c for word, c in row.items()}


def local_series(order):
    """Return (degree, q-power, coefficient) triples for sigma and 1/sigma."""
    # Airy products: https://dlmf.nist.gov/9.7#E2, #E5, #E7.
    # With the Airy argument s/2**(2/3), the small quantity is
    # 3*s**(-3/2), so the following coefficients are 3**k * u_k.
    airy = [Q(1)]
    for k in range(1, order+1):
        airy.append(airy[-1]*Q((6*k-5)*(6*k-1), 24*k))
    tau = []
    for n in range(0, order+1, 2):
        tau.append(sum((-1)**k*airy[k]*airy[n-k] for k in range(n+1)))
    reciprocal = [Q(1)]
    for k in range(1, len(tau)):
        reciprocal.append(-sum(tau[j]*reciprocal[k-j] for j in range(1, k+1)))

    def expand(coefficients, exponent):
        # Sum c_k e**(2k) (1-e*q)**(-exponent-3k).
        terms = []
        for k, value in enumerate(coefficients):
            for r in range(order+1-2*k):
                if value:
                    terms.append((2*k+r, r, value))
                value *= (exponent+3*k+r)/(r+1)
        return terms

    return expand(tau, Q(1, 2)), expand(reciprocal, Q(-1, 2))


def generate(order, *, return_trajectory=False):
    """Return the corrections indexed by degree (zero is empty).

    With return_trajectory=True, also return q_j and d_j as e-series of
    harmonic words, for use in the two-branch critical-weight expansion.
    """
    if order < 1:
        raise ValueError("order must be positive")
    sigma, reciprocal = local_series(order)
    # All these arrays are formal e-series.  Polynomial coefficients
    # are sparse harmonic-word expressions, except in local_series.
    offset = []       # P_j - j
    inverse = []      # 1/P_j
    positions = []    # q_j
    steps = []        # d = sigma(q_j)/P_j
    answer = []

    @lru_cache(None)
    def monomial(a, b, n):
        """[e**n] q_j**a d**b; called only after the needed rows are final."""
        if not (a or b):
            return ONE if n == 0 else {}
        if (a, b) == (1, 0):
            return positions[n]
        if (a, b) == (0, 1):
            return steps[n]
        base, r, s = (steps, a, b-1) if b else (positions, a-1, b)
        result = {}
        for k in range(n+1):
            collect(result, multiply(base[k], monomial(r, s, n-k)))
        return result

    for n in range(order+1):
        # P_{j+1}-P_j-1 = -d int_0^1 v sigma''(q_j+v d) dv.
        # A term c*q**r yields -c*(l-1)*binom(r,l) q**(r-l) d**(l-1).
        jump = {}
        initial = Q(0)
        for degree, r, c in sigma:
            if degree == n and r == 1:
                initial -= c                    # P_1 - 1 = -sigma'(0)
            if degree <= n:
                for l in range(2, r+1):
                    collect(jump, monomial(r-l, l-1, n-degree),
                            -c*(l-1)*comb(r, l))
        p = prefix(jump)
        if initial:
            collect(p, ONE, initial)
        offset.append(p)

        # Solve P_j * inverse = 1 and P_j * d = sigma(q_j).
        # At order n, the RHS for d only uses q_j through order n-1.
        inv = ONE.copy() if n == 0 else {}
        step = {}
        for degree, r, c in sigma:
            if degree <= n:
                collect(step, monomial(r, 0, n-degree), c)
        for k in range(1, n+1):
            collect(inv, multiply(offset[k], inverse[n-k]), -1)
            collect(step, multiply(offset[k], steps[n-k]), -1)
        inverse.append(over_j(inv))
        steps.append(over_j(step))
        positions.append(prefix(steps[n]))

        # I_j = 1/P_j + d**2 int_0^1 (1-v) (1/sigma)'(q_j+v d) dv.
        # The constant term 1/j has already been removed below.
        correction = inverse[n].copy() if n else {}
        for degree, r, c in reciprocal:
            if degree <= n:
                for l in range(1, r+1):
                    collect(correction, monomial(r-l, l+1, n-degree),
                            c*comb(r, l)/(l+1))
        for word, value in correction.items():
            require(word[0] >= 2 and min(word) > 0, ("divergent MZV", n, word))
            require(sum(word) <= n+1 and (n+1-sum(word)) % 2 == 0,
                    ("weight or parity", n, word))
            require(isinstance(value, Q), ("inexact coefficient", n, word))
        answer.append(correction)
    monomial.cache_clear()
    if return_trajectory:
        return answer, positions, steps
    return answer


def finite_model(order, count):
    """Independent scalar checks via the Riccati field and the primitive log M.

    Unlike the word calculation, this advances Y_j=1-e*q_j and raw reciprocal
    spacing B_j directly.  It uses neither the Airy convolution nor Taylor
    integration of 1/sigma, and never takes harmonic products.
    """
    field = [Q(1)]
    tau = [Q(1)]
    for n in range(1, order+2):
        # g(-s)=sqrt(s)*G(s**(-3/2)); g**2+2*dg/ds=s.
        field.append(((3*n-4)*field[-1]
                      -sum(field[k]*field[n-k] for k in range(1, n)))/2)
        # tau(-s)=s**(-1/2)*T(s**(-3/2)); d tau/dx = 1-g*tau.
        tau.append(-Q(3*n-2, 2)*tau[-1]
                   -sum(field[k]*tau[n-k] for k in range(1, n+1)))
    log_tau = [Q(0)]
    log_mass = [Q(0)]
    for n in range(1, order+1):
        log_tau.append(tau[n]-sum(k*log_tau[k]*tau[n-k] for k in range(1, n))/Q(n))
        log_mass.append(log_tau[n]+2*field[n+1]/(3*n))

    def power(row, p, degree):
        require(row[0] == 1, "scalar series constant")
        result = [Q(1)]
        for n in range(1, degree+1):
            result.append(sum(((p+1)*k-n)*row[k]*result[n-k]
                              for k in range(1, n+1))/n)
        return result

    def rescale(coefficients, y, exponent):
        result = [Q(0)]*(order+1)
        for k, coefficient in enumerate(coefficients[:order+1]):
            if coefficient:
                for n, value in enumerate(power(y, exponent-Q(3*k, 2), order-k)):
                    result[n+k] += coefficient*value
        return result

    # The leading term in log M has degree -1; keep Y one degree longer.
    y = [Q(1)]+[Q(0)]*(order+1)
    b = [Q(0)]*(order+1)
    for j in range(1, count+1):
        for n, value in enumerate(rescale(field, y, Q(1, 2))):
            b[n] += value
        require(b[0] == j, ("reciprocal spacing", j))
        gap = [1/b[0]]
        for n in range(1, order+1):
            gap.append(-sum(b[k]*gap[n-k] for k in range(1, n+1))/b[0])
        next_y = [Q(1)]+[y[k+1]-gap[k] for k in range(order+1)]
        old_lead = power(y, Q(3, 2), order+1)
        new_lead = power(next_y, Q(3, 2), order+1)
        old_mass = rescale(log_mass, y, 0)
        new_mass = rescale(log_mass, next_y, 0)
        yield [Q(2, 3)*(old_lead[n+1]-new_lead[n+1])+new_mass[n]-old_mass[n]
               for n in range(order+1)]
        y = next_y


def self_check(rows, count=8):
    """Check strict summation convention, low orders, and every generated degree."""
    expected = [
        {},
        {(2,): Q(1, 4)},
        {(3,): Q(-1, 24)},
        {(2,): Q(35, 32), (4,): Q(-9, 64),
         (2, 2): Q(5, 32), (3, 1): Q(-5, 16)},
    ]
    for n, (actual, reference) in enumerate(zip(rows, expected)):
        require(actual == reference, ("low order", n, actual, reference))

    @lru_cache(None)
    def harmonic(limit, word):
        if not word:
            return Q(1)
        if len(word) > limit:
            return Q(0)
        return sum(harmonic(k-1, word[1:]) / k**word[0]
                   for k in range(len(word), limit+1))

    order = len(rows)-1
    for j, increments in enumerate(finite_model(order, count), 1):
        require(increments[0] == Q(1, j), ("leading increment", j))
        for n in range(1, order+1):
            got = sum(c*harmonic(j-1, word[1:])/j**word[0]
                      for word, c in rows[n].items())
            require(got == increments[n], ("log-mass increment", j, n, got, increments[n]))
    harmonic.cache_clear()
    return f"PASS: degrees 1..{order}; low orders and {count} exact scalar steps."


def terms(row):
    return sorted(row.items(), key=lambda item: (sum(item[0]), len(item[0]), item[0]))


def expression(row):
    pieces = []
    for word, c in terms(row):
        sign = (" - " if c < 0 else " + ") if pieces else ("-" if c < 0 else "")
        factor = "" if abs(c) == 1 else str(abs(c))+"*"
        pieces.append(sign+factor+"zeta("+",".join(map(str, word))+")")
    return "".join(pieces) or "0"


def main():
    parser = ArgumentParser(description="Generate strict MZV coefficients by harmonic stuffles.")
    parser.add_argument("degree", type=int, nargs="?", help="highest order in e (default: 6)")
    parser.add_argument("--order", type=int, help="alternative to the positional degree")
    parser.add_argument("--json", action="store_true", help="write structured terms to stdout")
    args = parser.parse_args()
    if args.degree is not None and args.order is not None:
        parser.error("choose either a positional degree or --order")
    order = args.order if args.order is not None else args.degree
    if order is None:
        order = 6
    if order < 1:
        parser.error("order must be a positive integer")
    rows = generate(order)
    # Include a nonempty range of indices even for the deepest words.
    message = self_check(rows, count=max(8, order+1))
    if args.json:
        print(message, file=sys.stderr)
        print(json.dumps({
            "quantity": "-log(eta*M_c(-A))-gamma",
            "variable": "e=A^(-3/2)",
            "indices": "n1 > n2 > ... > nr >= 1",
            "coefficients": {
                n: [{"word": word, "factor": str(c)} for word, c in terms(row)]
                for n, row in enumerate(rows) if n},
        }, indent=2))
    else:
        print(message)
        print("-log(eta*M_c(-A))-gamma; e=A^(-3/2); strict descending indices.")
        for n in range(1, order+1):
            print(f"[e^{n}] {expression(rows[n])}")


if __name__ == "__main__":
    main()
