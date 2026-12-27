"""Finite interpolation test on [1,2] for T phi(x) = sum_{n>=1} phi(nx)/n!.

Only Python's standard library. Run with: python -I verify_interval.py
The output is a precision/truncation comparison, not an interval proof.
"""
from decimal import Decimal as D, localcontext
from math import factorial

DEN = 64
TRAIN = tuple(range(DEN, 2 * DEN + 1, 4))
HOLD = tuple(range(DEN + 1, 2 * DEN, 2))
LEVELS = (1, 2, 3, 4)
ZERO = D(0)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), ZERO)


def cosine(integer):
    """cos(integer / DEN), via small-angle Taylor series and doubling."""
    k = max(0, integer.bit_length() - 3)
    minus_square = -(D(integer) / (DEN << k)) ** 2
    term = value = D(1)
    r = 0
    while True:
        r += 2
        term = term * minus_square / (r * (r - 1))
        updated = value + term
        if updated == value:
            break
        value = updated
    for _ in range(k):
        value = 2 * value * value - 1
    return value


def target(index, cutoff, harmonics):
    """Truncated T[exp(-z^2) sum_{j>=1} exp(-j!) cos(j! z)](index/DEN)."""
    with localcontext() as ctx:
        ctx.prec += 24
        gaussian = (-(D(index) / DEN) ** 2).exp()
        weighted = [gaussian ** (n*n) / factorial(n) for n in range(1, cutoff+1)]
        value = ZERO
        for j in range(1, harmonics + 1):
            frequency = factorial(j)
            base = cosine(frequency * index)
            previous, current = D(1), base
            partial = ZERO
            for weight in weighted:
                partial += weight * current
                previous, current = current, 2 * base * current - previous
            value += D(-frequency).exp() * partial
    return +value


def gram_evaluator(cutoff):
    """Collect pairs by exact integer difference |nx-my| * DEN before division."""
    total = factorial(cutoff)
    weights = [total // factorial(n) for n in range(1, cutoff + 1)]
    products = [[u * v for v in weights] for u in weights]
    width2 = 16 * DEN * DEN
    kernel = [D(width2) / ((width2 + d*d) * total**2)
              for d in range(2 * DEN * cutoff + 1)]

    def entry(x, y):
        groups = {}
        for n, row in enumerate(products, 1):
            nx = n * x
            for m, product in enumerate(row, 1):
                d = abs(nx - m * y)
                groups[d] = groups.get(d, 0) + product
        return sum((kernel[d] * w for d, w in groups.items()), ZERO)

    return entry


def check_scaling():
    """Check grouped Gram against raw fractions, and cosine against direct Taylor."""
    from fractions import Fraction
    with localcontext() as ctx:
        ctx.prec = 78
        grouped = gram_evaluator(9)
        for x, y in [(64, 64), (65, 128), (77, 92), (128, 80)]:
            exact = sum(Fraction(16 * DEN**2, (16 * DEN**2 + (n*x-m*y)**2)
                                 * factorial(n) * factorial(m))
                        for n in range(1, 10) for m in range(1, 10))
            if abs(grouped(x, y) - D(exact.numerator) / exact.denominator) > D("1e-73"):
                raise ArithmeticError("Gram scaling mismatch")
        for x in [64, 77, 128]:
            for freq in [1, 6, 120, 720]:
                index = x * freq
                angle = D(index) / DEN
                with localcontext() as direct:
                    # Direct Taylor at angles <= 1440 loses at most about 630 digits.
                    direct.prec = 100 + int(angle) // 2
                    term = value = D(1)
                    for k in range(2, 6002, 2):
                        term = -term * angle * angle / (k * (k - 1))
                        value += term
                        if abs(term) < D("1e-86"):
                            break
                if abs(cosine(index) - value) > D("1e-65"):
                    raise ArithmeticError("cosine mismatch")


def cholesky(matrix, rhs):
    """Solve L v = rhs and L^T alpha = v; v^T v is the squared norm."""
    size = len(rhs)
    lower = []
    v = []
    for i, row in enumerate(matrix):
        current = []
        for j in range(i):
            current.append((row[j] - dot(current, lower[j][:j])) / lower[j][j])
        pivot = row[i] - dot(current, current)
        if pivot <= 0:
            raise ArithmeticError("non-positive Cholesky pivot")
        diag = pivot.sqrt()
        v.append((rhs[i] - dot(current, v)) / diag)
        lower.append(current + [diag])
    alpha = [ZERO] * size
    for i in reversed(range(size)):
        upper = sum((lower[j][i] * alpha[j] for j in range(i + 1, size)), ZERO)
        alpha[i] = (v[i] - upper) / lower[i][i]
    norm2 = dot(v, v)
    explicit = dot(alpha, [dot(row, alpha) for row in matrix])
    if abs(norm2 - explicit) > norm2 * D("1e-30"):
        raise ArithmeticError("alpha^T G alpha did not match the Cholesky norm")
    return alpha, norm2.sqrt()


def residual(table, values, train, points, alpha):
    return max(abs(values[x] + dot([table[x, y] for y in train], alpha))
               for x in points)


def solve(precision, cutoff, harmonics):
    with localcontext() as ctx:
        ctx.prec = precision
        entry = gram_evaluator(cutoff)
        values = {x: target(x, cutoff, harmonics) for x in TRAIN + HOLD}
        table = {}
        for x in TRAIN + HOLD:
            for y in TRAIN:
                if (x, y) not in table:
                    table[x, y] = table[y, x] = entry(x, y)
        records = {}
        for h in LEVELS:
            train = TRAIN[::2**(4-h)]
            matrix = [[table[x, y] for y in train] for x in train]
            alpha, norm = cholesky(matrix, [-values[x] for x in train])
            inside = residual(table, values, train, train, alpha)
            outside = residual(table, values, train, HOLD, alpha)
            records[h] = train, alpha, norm, inside, outside
    return records, table, values


def main():
    check_scaling()
    # Same truncation with increased precision, then longer sums at that precision.
    configs = ((76, 44, 5), (124, 44, 5), (124, 72, 6))
    runs = [solve(*config) for config in configs]
    reference, gram, values = runs[-1]
    print("Training x=1+i/2^h. Holdout x=1+(2i+1)/64, i=0..31.")
    print("G and T: 1 <= n,m <= N. Base spectrum: 1 <= j <= J.")
    print("digits N J h count   max_train   max_holdout      norm          max_train_in_reference")
    with localcontext() as ctx:
        ctx.prec = 124
        for config, (records, _, _) in zip(configs, runs):
            for h, (train, alpha, norm, inside, outside) in records.items():
                fresh = residual(gram, values, train, train, alpha)
                p, n, j = config
                print(f"{p:3}   {n} {j} {h} {len(train):3}   {inside:.3E}   "
                      f"{outside:.6E}   {norm:.9E}   {fresh:.3E}")
        print("Reference max |T phi0| on holdout:", f"{max(abs(values[x]) for x in HOLD):.9E}")
        # With the same fixed coefficients, the tail of G is <=4 R_N and that of
        # the target is <=R_N+4 exp(-(J+1)!), where R_N bounds sum_{k>N} 1/k!.
        # This estimates series truncation only, not rounding or the change in
        # coefficients one might get by solving a different system.
        _, n, j = configs[-1]
        tail = D(n + 2) / ((n + 1) * factorial(n + 1))
        base_tail = 4 * D(-factorial(j + 1)).exp()
        print("Reference h   norm              max_holdout       sum_abs_alpha   truncation_only")
        for h, (_, alpha, norm, inside, outside) in reference.items():
            alpha_mass = sum(map(abs, alpha))
            fixed_tail = (1 + 4 * alpha_mass) * tail + base_tail
            print(f"          {h}   {norm:.12E}   {outside:.12E}   "
                  f"{alpha_mass:.6E}      {fixed_tail:.3E}")
        print("Pairwise maximum changes across levels (absolute, except alpha):")
        for label, left, right in [("digits", runs[0][0], runs[1][0]),
                                   ("cutoff", runs[1][0], runs[2][0])]:
            norm_gap = max(abs(left[h][2] - right[h][2]) for h in LEVELS)
            hold_gap = max(abs(left[h][4] - right[h][4]) for h in LEVELS)
            alpha_gap = max(max(abs(a-b) for a,b in zip(left[h][1], right[h][1]))
                            / max(map(abs, right[h][1])) for h in LEVELS)
            print(f"{label}: norm {norm_gap:.3E}, holdout {hold_gap:.3E}, "
                  f"alpha relative infinity norm {alpha_gap:.3E}")
        print("Scaling checks: 4 rational Gram entries and 12 direct Taylor cosines passed.")
        print("truncation_only: fixed-alpha series tail bound, shown rounded; excludes arithmetic errors.")
        print("Finite check only. Holdout samples do not bound a continuum supremum.")


if __name__ == "__main__":
    main()
