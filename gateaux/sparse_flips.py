from fractions import Fraction as F


def check(condition, flag):
    if not condition:
        raise ArithmeticError(flag)


def arctangent_bounds(denominator):
    x = F(1, denominator)
    lower = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(16))
    upper = lower + x ** 33 / 33
    return lower, upper


def pi_bounds():
    # tan(4 atan(1/5) - atan(1/239)) = 1，角位于 (0, π/2)。
    twice = lambda value: 2 * value / (1 - value ** 2)
    tangent = twice(twice(F(1, 5)))
    check((tangent - F(1, 239)) / (1 + tangent / 239) == 1, "Machin 恒等式")
    left_a, right_a = arctangent_bounds(5)
    left_b, right_b = arctangent_bounds(239)
    return 16 * left_a - 4 * right_b, 16 * right_a - 4 * left_b


def show_interval(value):
    scale = 10 ** 9
    numerator = (value * scale) // 1
    return f"[{numerator}/{scale}, {(numerator + 1)}/{scale}]"


def verify_constants():
    low_pi, high_pi = pi_bounds()
    check(3 < low_pi < high_pi < F(22, 7), "圆周率")
    eps = F(1, 100)
    # sin x ≤ x，sin x ≥ x-x³/6，0≤x≤1。
    x = low_pi * eps / 4
    upper_cost = 2 / (1 + x - x ** 3 / 6)
    lower_cost = 2 / (1 + high_pi * eps / 2)
    check(F("1.969") < lower_cost < upper_cost < F("1.985"), "百分之一例")
    check(F(12, 13) + F(224, 13 * 256) / low_pi < F(".95"), "稀疏余量")
    check(F(".95") + 2 * F(".01") <= F(".97") < 1, "换矩余量")
    check(F(4, 3) ** 4 / F(128, 45) > F("1.02") ** 4, "抛物窗一阶系数")
    check(4 * F(12, 13) == 2 * F(24, 13), "侧翼上界")
    print("ε=1/100，代价/d 的有理下界所在区间", show_interval(lower_cost))
    print("ε=1/100，代价/d 的有理上界所在区间", show_interval(upper_cost))
    print("显式角窗余量、换矩余量及一阶常数不等式全部通过。")


def verify_sparse_tail():
    eps = F(1, 100)
    start = 1
    while start < 256 / eps:
        start *= 2
    powers = [start * 2 ** j for j in range(24)]
    tests = set()
    for p in powers[:20]:
        for offset in [-3, -1, 0, 1, 3]:
            tests.add(p + offset)
            tests.add(3 * p // 2 + offset)
    tests.update([0, -start, 1, start // 2])
    worst = F(0)
    for k in tests:
        nearest = min(powers, key=lambda p: abs(k - p))
        partial = sum(F(1, abs(k - p)) for p in powers if p != nearest)
        # 后续 p ≥ 2 × 最末项且 p≥2k，故无穷尾总和 ≤ 2 / 最末项。
        check(powers[-1] >= k, "尾部起点")
        upper = partial + F(2, powers[-1])
        check(upper <= F(4, start), ("稀疏和", k))
        worst = max(worst, start * upper)
    print(f"首个保留翻号位置 {start}，检验 {len(tests)} 个整数位置。")
    print("首位置乘倒距离和（含尾界）的最大检验上界所在区间", show_interval(worst))


if __name__ == "__main__":
    print("python -I -B -OO -X utf8 sparse_flips.py")
    verify_constants()
    verify_sparse_tail()
