"""Witt counts and first discrepancy for the center certificate. Standard library."""
from collections import Counter
from fractions import Fraction

from verify_ring_edge_center import core_table, require
from verify_ring_edge_drift import budgets
from verify_ring_edge_full_window import dimension_lower, new_observations
from verify_ring_edge_series import cusp, series


def first_difference(band, cores):
    # H=prod_{i>=1} (1-x y^i)^(-1), truncated in y.
    limit = band+1
    h = Counter({(0, 0): 1})
    for i in range(1, limit+1):
        for j in range(i, limit+1):
            for d in range(1, j+1):
                h[d, j] += h[d-1, j-i]
    if band == 6:
        h[2, 6] += 1  # remove YQ, add XYQ and EYQ
    diff = Counter({(0, 0): 1, (1, 0): -1})
    for _, d, j in cores:
        diff[d, j] -= 1
    for (d, j), coefficient in h.items():
        diff[d, j] -= coefficient
        for i in range(limit-j+1):
            diff[d+1, j+i] += coefficient
            diff[d+4, j+i] += coefficient*cusp(i)
            if i >= 3:
                diff[d+2, j+i] -= coefficient*cusp(i-3)
    require(all(j == limit or not c for (_, j), c in diff.items()), ("agreement", band))
    result = {d: c for (d, j), c in diff.items() if c}
    expected = {4: [2, 3, 3, 5, 5, 3, 1, 1],
                5: [2, 4, 6, 7, 8, 6, 3, 1, 1],
                6: [3, 6, 6, 11, 11, 9, 6, 3, 1, 1]}[band]
    require(result == dict(enumerate(expected, 2)), ("difference", result))
    rho = .7245
    for _ in range(5):
        rho -= (rho+rho**4-1)/(1+4*rho**3)
    kappa = sum(c*rho**d for d, c in result.items())*(1+4*rho**3)**band/rho
    print(f"band {band}, letters={len(cores)+1}, first difference={expected}, kappa={kappa}")
    return result


def check():
    limit, maximum = 100, 29
    upper = series("upper", limit, maximum)
    bk = series("BK", limit, maximum)
    words = [1]
    for d in range(1, limit+1):
        words.append(words[-1]+(words[d-4] if d >= 4 else 0))
    totals = {}
    for band in (4, 5, 6):
        cores = tuple(core_table(band))
        first = first_difference(band, cores)
        for d, j, counts in budgets(limit, maximum, 1, cores):
            total = sum(counts.values())
            totals[band, d, j] = total
            require(0 <= total <= upper[d][j], ("upper", d, j))
            if j <= band+1:
                gap = int(d == 1 and j > 0) + int(band == 6 and (d, j) == (2, 6))
                if j == band+1:
                    gap += sum(a*words[d-k] for k, a in first.items() if k <= d)
                    # In -log(H+x^2 y^6), y^7 contributes +x^3 relative to -log H.
                    gap -= int(band == 6 and d == 3)
                require(bk[d][j]-total == gap, ("exact gap", band, d, j, bk[d][j]-total, gap))
            if (d, j) == (100, 20):
                r = 10
                formal = sum(new_observations(d+1, 2*d+2*j, i) for i in range(1, r+1))
                hidden = sum(c for k, c in counts.items() if k > r)
                fraction = Fraction(formal, max(total, formal+hidden))
                require(hidden >= dimension_lower(d, j, r), "hidden sample")
                print(f"  100,20,10: T={total}, forced hidden={hidden}, formal={formal}, "
                      f"visible at most {float(fraction)*100:.11f}%")
    for d in (10, 15, 16, 17, 18, 24, 50):
        print(d, [bk[d][j] for j in (4, 5, 6)], totals[6, d, 7], upper[d][7])
    print(f"PASS: {limit*(maximum+1)} cells per family; exact head and first discrepancy")


if __name__ == "__main__":
    check()
