from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def root_interval(value):
    scale = 10**18
    check(value >= 0, "需要非负根号")
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    left, right = F(lower, scale), F(lower + 1, scale)
    check(left**2 <= value < right**2, "整数开方")
    return left, right


def decimal_down(value, precision=12):
    scale = 10**precision
    integer = value * scale // 1
    return f"{integer // scale}.{integer % scale:0{precision}d}"


def price_tables():
    data_path = Path(__file__).with_name("double_energy.json")
    reciprocal = json.loads(data_path.read_text("ascii"))["reciprocal"]
    total = sum(reciprocal)
    second = (total * total - sum(x * x for x in reciprocal)) // 2
    exact_old = [F(x * x * (total * (total - x) - second), second * second)
                 for x in reciprocal]
    upper_old = list(map(F, [".740133125513", ".481578616697", ".055980712259",
                              ".003002059903", ".000156518347", ".000007622013",
                              ".000000006129832", ".000000000005828686"]))
    check(len(exact_old) == len(upper_old) == 8, "原比例数目")
    check(all(0 < exact <= upper for exact, upper in zip(exact_old, upper_old)), "旧价上取")
    new = list(map(F, [".79", ".51", ".046", ".003", ".0001565183466", ".0000076220126",
                       ".00000000612983", ".00000000000582868"]))
    return [F(1), *new], [F(1), *upper_old]


def verify():
    print("python -I -B -OO -X utf8 split_column.py")
    print("有理数及整数开方；下列小数若未写不等号，仅展示向下截断值。")
    common = F(3, 5)
    lift_squared = F(18, 5)
    spectrum = [F(4, 7) * value for value in (F(269, 50), 18, 70, 307, 1400, 49000, 1590000)]
    indices = range(8)
    rows = [[(-1) ** ((i & j).bit_count()) for j in indices] for i in indices]
    for i in indices:
        for j in indices:
            check(sum(a * b for a, b in zip(rows[i], rows[j])) == 8 * (i == j), "符号正交")
    radius = 1 / sum(1 / x for x in spectrum)
    check(radius == F(11029785480000, 5012907054461), "原八列内切半径平方")
    coordinates = [radius * sum(rows[i][j] / spectrum[i - 1] for i in range(1, 8))
                   for j in indices]
    parameter = lift_squared / 64
    shortest = common**2 + parameter / (1 + parameter / radius)
    square_roots = [root_interval(1 - parameter * b * b / (radius + parameter))
                    for b in coordinates]
    lower = radius / (sum(pair[1] for pair in square_roots) / 8)**2
    upper = radius / (sum(pair[0] for pair in square_roots) / 8)**2
    check(F("2.2315") < lower <= upper < F("2.2316"), "单副本内切半径平方")
    check(F(".6440")**2 < shortest < F(".6441")**2, "仿射最短模")
    print("八列 F =", radius, "；升高后 F₊ 上端截断", decimal_down(upper))
    print("单副本面仿射最短模", decimal_down(root_interval(shortest)[0]))
    check(upper < F(".983")**2 + 2 * F(".983") * root_interval(shortest)[0],
          "单副本面全部差额")
    check(lift_squared < F(".883")**2 + 2 * F(".883") * root_interval(common**2 + radius)[0],
          "删其余列面全部差额")
    check(max(lift_squared, upper) < 1 / F(".47")**2, "每个面平方增量")
    print("2 个单副本面差额 < 0.983，7 个其余面 < 0.883；全体面平方增量 < 1/0.47²。")

    check((common + F("1.000086"))**2 < common**2 + radius, "全体峰值下界")
    check(upper + parameter < F("2.28785"), "截距")
    check(4 * parameter**2 < F(".076")**2 * radius and parameter < F(".026") * radius,
          "一次二次项")
    check(upper + lift_squared < F("5.8316") < 1 + 2 * 3, "大于等于三")
    check(F(".076") + 3 * F(".026") == F(".154")
          and F("2.28785") + F(".154") < 3, "一到三")
    cutoff = F(".28")
    check(F(".076") + F(".026") == F(".102"), "小于一")
    check((F("2.28785") + F(".102") * cutoff - 1)**2 < 4 * (common**2 + cutoff**2),
          "0.28 端点")
    check(4 * cutoff**2 > F(".102")**2 * (common**2 + cutoff**2), "端点导数")
    check(common**2 + cutoff**2 + F("2.28785") + F(".102") * cutoff < F("1.660")**2,
          "峰值合力上端")
    peak = F("1.028")
    check((F("2.28785") - peak**2)**2 < common**2 * (4 * peak**2 - F(".102")**2),
          "全体峰值上界")
    print("全局最大差 ∈ (1.000086,1.028)；所有越 1 点的合力 ∈ [0.6,0.660)。")

    new, old = price_tables()
    totals = [[], []]
    for column in [0, *indices]:
        squares = [common**2, lift_squared if column == 0 else F(0)] + [
            x * rows[i][column]**2 for i, x in enumerate(spectrum, 1)]
        for j, prices in enumerate((new, old)):
            totals[j].append(sum(p * x for p, x in zip(prices, squares)))
    check(len(totals[0]) == len(totals[1]) == 9, "逐列核验")
    check(max(totals[0]) < F("5.398761") < F("2.334249643")**2, "新价")
    check(max(totals[1]) < F("5.234606") < F("2.34306")**2, "旧价")
    check(common**2 < F(".617")**2, "尾谱")
    print("新价最大费用平方", max(totals[0]), "；旧价上取后", max(totals[1]))
    print("九列逐列预算及尾谱全部通过。")


if __name__ == "__main__":
    verify()
