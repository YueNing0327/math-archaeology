"""Right bracket [L,E] of the single-endpoint detector at weight 214.
Python 3 and PowerShell 7. See ring-memory-guide.md for interpretation.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import argparse

from verify_ring_clock_flow import calculate, TAGS, conditions, expand, mr
from verify_ring_edge_depth_finite import lifted, require, readings
from verify_ring_bridge_poles import bracket


def literal(data, prime, full=False):
    e, f = lifted(3), lifted(5)
    a = bracket(e, f, 3, 5)

    def check(w, word, scale, index):
        table = bracket(word, e, w-3, 3)
        c, a_value, b_value = readings(w, [288*x for x in table])
        h = Q(3, 2)**w
        expected = tuple(mr(v/scale, prime) for v in (c, a_value*h/2, b_value*h+2*c))
        actual = tuple(t[index] for t in data)
        require(actual == expected, ("literal word comparison", w, actual, expected))
        print("PASS: independent binary-word cut", w, expected, flush=True)

    check(14, bracket(e, a, 3, 8), 18, (0, 0, 0))
    if full:
        check(22, bracket(bracket(a, e, 8, 3), a, 11, 8), 18**2, (1, 0, 0))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, choices=(1009, 1013), default=1009)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=3)
    parser.add_argument("--literal22", action="store_true",
                        help="also enumerate the weight-22 binary table for an independent check")
    args = parser.parse_args()
    p = args.prime
    with ThreadPoolExecutor(args.jobs) as pool:
        data = list(pool.map(lambda tag: calculate(tag, p, outer=True), TAGS))
    literal(data, p, args.literal22)
    terms = expand(conditions())
    require(len(terms) == 216, "detector polynomial")
    c, r, z = [sum(table[key]*v for key, v in terms.items()) % p for table in data]
    lam = pow(2*pow(3, -1, p), 214, p)
    final = (c, c, 2*r*lam % p, (z-2*c)*lam % p)
    require(final == {1009: (884, 884, 369, 324), 1013: (521, 521, 604, 353)}[p],
            ("even detector", p, final))
    print("PASS: weight 214, raw", (c, r, z), "Airy", final, "modulo", p)


if __name__ == "__main__":
    main()
