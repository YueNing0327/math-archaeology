"""Exact Airy / ordered endpoint comparison. Python 3 and PowerShell 7.
No downloaded data or external mathematical packages. See ring-clock-flow.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import subprocess

from verify_ring_order_two import conditions, expand, numeric, reduced, mr, evaluate
from verify_ring_bridge_poles import bracket
from verify_ring_edge_depth_finite import lifted, readings, require

CASES = (0, 1, 25, 26, 27)
TAGS = ("C", "a", "Z")
EXPECTED = {
    1009: ((717, 210, 320), 78, 774),
    1013: ((573, 626, 136), 921, 176),
}


def calculate(tag, p, outer=False):
    cases = (0, 1, 25) if outer else CASES
    require(tag in TAGS and p in EXPECTED, "case")
    command = """
    $ErrorActionPreference = 'Stop'
    Add-Type -Path ./verify_ring_clock_flow.cs -CompilerOptions '/optimize','/checked+'
    foreach ($level in @(LEVELS)) {
        [ClockFlow]::Run($level, PRIME, 'TAG', (8*$level+BASE))
    }
    """.replace("PRIME", str(p)).replace("TAG", tag)
    command = command.replace("LEVELS", ",".join(map(str, cases))).replace("BASE", "14" if outer else "11")
    result = subprocess.run(["pwsh", "-NoProfile", "-NonInteractive", "-Command", command],
                            check=True, cwd=Path(__file__).resolve().parent,
                            stdout=subprocess.PIPE)
    data = {}
    for line in result.stdout.decode("utf-8-sig").splitlines():
        i, j, k, value = map(int, line.split())
        require((i, j, k) not in data and 0 <= value < p, "certificate record")
        data[i, j, k] = value
    keys = {(i, j, n-i-j) for n in cases for i in range(n+1) for j in range(n+1-i)}
    require(set(data) == keys, "coverage")
    # ad_A^r [E,F] = ad_A^r A = 0 for r positive.
    for n in cases:
        for i in range(n):
            total = sum(comb(n-i, j)*data[i, j, n-i-j] for j in range(n+1-i))
            require(total % p == 0, ("Jacobi", tag, p, n, i))
    print(f"PASS: checked PBW table and Jacobi relations {tag} {p}", flush=True)
    return data


def test_small(data, p):
    def check(w, raw, scale, key):
        # readings uses a denominator 288. Raw has scales 1 and 18 per E,F.
        c, a, b = readings(w, [x*288 for x in raw])
        lam = Q(3, 2)**w
        target = (c, lam*a/2, lam*b+2*c)
        require(tuple(mr(v/scale, p) for v in target) ==
                tuple(table[key] for table in data), ("literal words", key))
    e, f = lifted(3), lifted(5)
    a = bracket(e, f, 3, 5)
    ae = bracket(a, e, 8, 3)
    af = bracket(a, f, 8, 5)
    check(11, bracket(e, a, 3, 8), 18, (0, 0, 0))
    check(19, bracket(ae, a, 11, 8), 18**2, (1, 0, 0))
    check(19, bracket(e, bracket(e, af, 3, 13), 3, 16), 18**2, (0, 0, 1))
    print("PASS: literal cuts at weights 11 and 19.", flush=True)


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*determinant([v[:i]+v[i+1:] for v in rows[1:]])
               for i, x in enumerate(rows[0]))


def endpoint_data(p):
    a, b = (0, 0, 0), (0, 1, 1)
    for first, second in ((a, b), (b, a)):
        (e, f, _), v = numeric((1, 2, 3), first, second)
        yield reduced(e, p), reduced(f, p), [mr(x, p) for x in v]


def certificate(data, p):
    endpoints = list(endpoint_data(p))
    poly = expand(conditions())
    require(len(poly) == 216, "polynomial")
    for n in (25, 26, 27):
        weight = 8*n+11
        lam = pow(2*pow(3, -1, p), weight, p)
        rows = []
        for i in range(n-24):
            for j in range(n-24-i):
                k = n-25-i-j
                coefs = {(a+i, b+j, d+k): v for (a, b, d), v in poly.items()}
                c, r, z = [sum(table[key]*v for key, v in coefs.items()) % p
                           for table in data]
                row = [c, 2*r*lam % p, (z-2*c)*lam % p]
                if n == 27:
                    for e, f, v in endpoints:
                        h = evaluate(e, f, p, coefs, [(0, 0, 1)])[0, 0, 1]
                        row.append(sum(x*y for x, y in zip(h[0], v)) % p)
                print(weight, (i, j, k), row)
                rows.append(row)
        if n == 25:
            require(tuple(rows[0]) == EXPECTED[p][0] and all(rows[0]), "weight 211")
        else:
            size = 3 if n == 26 else 5
            det = determinant(rows[:size]) % p
            require(det and det == EXPECTED[p][n-25], ("determinant", weight, det))
            print("PASS: nonzero leading determinant", size, det, "modulo", p)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, choices=tuple(EXPECTED), default=1009)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3), default=3)
    opts = parser.parse_args()
    with ThreadPoolExecutor(opts.jobs) as pool:
        data = list(pool.map(lambda tag: calculate(tag, opts.prime), TAGS))
    test_small(data, opts.prime)
    certificate(data, opts.prime)


if __name__ == "__main__":
    main()
