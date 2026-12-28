"""Exact PBW and marked-budget checks for ring-edge-drift.md. Standard library."""
from collections import Counter
from fractions import Fraction
from math import erfc, gcd, sqrt

from verify_ring_edge_full_window import dimension_lower, new_observations
from verify_ring_edge_mixed import CORE, require
from verify_ring_edge_series import cusp, mobius, series
from verify_ring_edge_window import histogram, scales


# P is the weight-11 ordinary letter and I the weight-20 marker.
NEW_CORES = ("XP", "YH", "YYZ", "ZXZ", "YYXZ", "I", "YYYXY", "PE",
             "YG", "ZF", "YYF", "YHE", "ZZE", "YYZE", "YYYYE")
FOURTH = Counter(len(name) + (3 if name[-1] in "EFGI" else 0) for name in NEW_CORES)


def fourth_polynomial():
    costs = dict(X=0, Y=1, Z=2, H=3, P=4, E=0, F=2, G=3, I=4)
    require(len(set(NEW_CORES)) == 15 and all(sum(costs[c] for c in name) == 4
                                              for name in NEW_CORES), "offset four")
    # H is the series of partitions of the offset with x marking part count.
    h = Counter({(0, 0): 1})
    for a in range(1, 5):
        for j in range(a, 5):
            for n in range(1, j+1):
                h[n, j] += h[n-1, j-a]
    product = Counter(h)
    for (n, j), value in h.items():
        for k in range(5-j):
            product[n+1, j+k] -= value
            product[n+4, j+k] -= value*cusp(k)
            if k >= 3:
                product[n+2, j+k] += value*cusp(k-3)
    product[0, 0] -= 1
    product[1, 0] += 1
    for _, length, j in CORE:
        product[length, j] += 1
    require({key: v for key, v in product.items() if v} ==
            {(n, 4): -a for n, a in FOURTH.items()}, product)


def budgets(limit, offset, charge, cores=CORE):
    """Stream integer rows of -x d/dx log P; invert before yielding each row."""
    terms = Counter((length, j, charge if j >= 2 else 1) for _, length, j in cores)
    terms[1, 0, 0] += 1
    span = max(d for d, _, _ in terms)
    saved = {}
    for d in range(1, limit+1):
        row = [[0]*(d+1) for _ in range(offset+1)]
        for (n, k, cost), multiplicity in terms.items():
            if k > offset or n > d:
                continue
            if n == d:
                row[k][cost] += d*multiplicity
                continue
            previous = saved[d-n]
            for j in range(k, offset+1):
                target = row[j]
                for s, count in enumerate(previous[j-k]):
                    if count:
                        target[s+cost] += multiplicity*count
        saved[d] = row
        for j in range(offset+1):
            values = row[j][:]
            common = gcd(j, d)
            for m in range(2, common+1):
                if common % m or not mobius(m):
                    continue
                for s, count in enumerate(saved[d//m][j//m]):
                    values[m*s] += mobius(m)*count
            require(all(v >= 0 and v % d == 0 for v in values), ("PBW", charge, d, j))
            yield d, j, {s+1: v//d for s, v in enumerate(values) if v}
        # Only recent rows and possible proper divisors of future depths remain useful.
        if d-span > limit//2:
            del saved[d-span]


def check(limit, offset, samples):
    upper = series("upper", limit, offset)
    old = series("slots", limit, offset)
    bk = series("BK", limit, offset)
    a = [1]
    for d in range(1, limit+1):
        a.append(a[-1]+(a[d-4] if d >= 4 else 0))
    for (d, j, easy), (other, k, hard) in zip(budgets(limit, offset, 1),
                                             budgets(limit, offset, 2), strict=True):
        total = sum(easy.values())
        require((d, j, total) == (other, k, sum(hard.values())), ("total", d, j))
        require(old[d][j] <= total <= upper[d][j], ("sandwich", d, j))
        if j <= 4:
            difference = int(d == 1 and j > 0)
            if j == 4:
                difference += sum(v*a[d-n] for n, v in FOURTH.items() if d >= n)
            require(bk[d][j]-total == difference, ("gap", d, j))
        exact = histogram(d, j) if d >= 2 and j <= 3 else None
        generous = tight = true = 0
        for r in range(1, d+2):
            generous += easy.get(r, 0)
            tight += hard.get(r, 0)
            require(tight <= generous, ("budgets", d, j, r))
            if exact is not None:
                true += exact[r]
                require(tight <= true <= generous, ("histogram", d, j, r))
        if (d, j) == (100, 20):
            full_bound(d, j, easy, 10)
        if (d, j) in samples:
            report(d, j, hard, easy, upper[d][j], old[d][j], bk[d][j])
    print(f"PASS: {limit*(offset+1)} cells; {4*(limit-1)} exact site distributions")


def report(d, j, hard, easy, upper, old, bk):
    total = sum(hard.values())
    print(f"d={d}, j={j}: old={old}, T={total}, B={bk}, U={upper}")
    p, _, _ = scales()
    beta = (1-4*p)/(1-3*p)-4*p+12*p*p
    for budget in (int(d*p), int(d*p+beta*j)):
        seen = sum(count for r, count in hard.items() if r <= budget)
        hidden = sum(count for r, count in easy.items() if r > budget)
        print(f"  sites={budget}, G interval {seen/upper:.9f} .. {(upper-hidden)/upper:.9f}")


def full_bound(d, j, easy, r):
    dimension = sum(easy.values())
    hidden = sum(count for sites, count in easy.items() if sites > r)
    maximum = sum(new_observations(d+1, 2*d+2*j, a) for a in range(1, r+1))
    before = Fraction(maximum, max(dimension_lower(d, j), maximum+dimension_lower(d, j, r)))
    after = Fraction(maximum, max(dimension, maximum+hidden))
    require(after < Fraction(2311, 10**7) < before, ("full bound", after, before))
    print(f"M depth={d}, j={j}, sites={r}, upper bounds {float(before):.10f} -> {float(after):.10f}")
    print(f"  formal visible={maximum}, T={dimension}, forced hidden={hidden}")


def constants():
    p, sigma, _ = scales()
    rho = (1-4*p)/(1-3*p)
    beta = rho-4*p+12*p*p
    kappa = sum(v*rho**n for n, v in FOURTH.items()) * (1+4*rho**3)**3 / rho
    print(f"rho={rho}, beta={beta}, kappa={kappa}, old center at j~sqrt(d): "
          f"{erfc(beta/(sqrt(2)*sigma))/2}")


if __name__ == "__main__":
    fourth_polynomial()
    constants()
    check(100, 29, {(15, 4), (25, 4), (50, 4), (100, 4), (100, 10)})
