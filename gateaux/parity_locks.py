from fractions import Fraction
from math import cos, isqrt, pi, sin


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def finite_root(period):
    # 仅在小整数余数表里检查旋转、掩码和矩阵行列式。
    for prime in range(2 * period + 1, 1000, 2 * period):
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        for root in range(2, prime):
            if pow(root, 2 * period, prime) == 1 and all(
                    pow(root, d, prime) != 1 for d in range(1, 2 * period)):
                return prime, root
    raise ArithmeticError("未找到小余数表")


def solve(matrix, right, prime):
    size = len(matrix)
    rows = [row + [b] for row, b in zip(matrix, right)]
    for i in range(size):
        pivot = next((j for j in range(i, size) if rows[j][i] != 0), None)
        check(pivot is not None, "连续行子矩阵退化")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inverse = pow(rows[i][i], -1, prime)
        rows[i] = [(inverse * value) % prime for value in rows[i]]
        for j in range(size):
            if i != j and rows[j][i]:
                rows[j] = [(a - rows[j][i] * b) % prime for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def verify_transforms(limit):
    polynomials = 0
    submatrices = 0
    for period in range(1, limit + 1):
        prime, root = finite_root(period)
        for parity in (0, 1):
            for mask in range(1 << period):
                free = [r for r in range(period) if mask >> r & 1]
                points = [pow(root, -2 * r - parity, prime) for r in free]
                coefficients = [1]
                for node in points:
                    coefficients = [(x - node * y) % prime for x, y in
                                    zip([0] + coefficients, coefficients + [0])]
                check(coefficients[0] != 0 and coefficients[-1] == 1, "端项不可消失")
                for r in range(period):
                    value = sum(c * pow(root, -j * (2 * r + parity), prime)
                                for j, c in enumerate(coefficients)) % prime
                    check((value == 0) == (r in free), "消去式")
                polynomials += 1
                # 逐一枚举所有列子集等价于检查任意更大掩码中的同样多列。
                if not free:
                    continue
                table = [[pow(point, j, prime) for point in points] for j in range(period)]
                for start in range(period):
                    visible = [(start + i) % period for i in range(len(free))]
                    solution = solve([table[j] for j in visible],
                                     [-int(j == 0) for j in visible], prime)
                    corrected = [(int(j == 0) + sum(a * b for a, b in zip(row, solution)))
                                 % prime for j, row in enumerate(table)]
                    check(all(corrected[j] == 0 for j in visible), "未能消掉可见极点")
                    for r in range(period):
                        if r not in free:
                            check(sum(c * pow(root, j * (2 * r + parity), prime)
                                      for j, c in enumerate(corrected)) % prime == 1,
                                  "修正改动了锁位")
                    submatrices += 1
    print(f"链周期 1–{limit}：{polynomials} 组消去多项式，{submatrices} 个连续行方阵通过。")


def free_fraction(period, locked):
    step = period if period % 2 else period // 2
    counts = [sum(1 - ((locked >> ((2 * j + parity) % period)) & 1)
                  for j in range(step)) for parity in (0, 1)]
    return Fraction(min(counts), step)


def verify_density(limit):
    masks = 0
    for period in range(1, limit + 1):
        observed = {}
        for mask in range(1 << period):
            count = mask.bit_count()
            rate = free_fraction(period, mask)
            if count in observed:
                low, high = observed[count]
                observed[count] = (min(rate, low), max(rate, high))
            else:
                observed[count] = (rate, rate)
            masks += 1
        for count, pair in observed.items():
            if period % 2:
                expected = (Fraction(period - count, period),) * 2
            else:
                half = period // 2
                expected = (Fraction(max(0, half - count), half),
                            Fraction(half - (count + 1) // 2, half))
            check(pair == expected, ("自由率极端", period, count, pair, expected))
    print(f"原周期 1–{limit}：{masks} 组掩码的自由率、密度极端均通过。")


def examples():
    for period, locks, expected in [(4, [0, 2], Fraction(0)), (4, [0, 1], Fraction(1, 2)),
                                    (6, [2, 3, 4, 5], Fraction(1, 3)),
                                    (6, [1, 3, 4, 5], Fraction(0))]:
        actual = free_fraction(period, sum(1 << v for v in locks))
        check(actual == expected, "示例自由率")
        angle = min(actual, Fraction(1, 2)) * pi / 2
        cost = 2 * cos(pi / 4 - angle) / (1 + sin(angle))
        print(f"模 {period} 锁 {locks}，较紧自由率 {actual}，代价约 {cost:.12f}")


if __name__ == "__main__":
    print("python -I -B -OO -X utf8 parity_locks.py")
    verify_transforms(10)
    verify_density(16)
    examples()
