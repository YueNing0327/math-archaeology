from fractions import Fraction as F
from itertools import combinations
from math import prod


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def elementary(values, order):
    return sum(prod(choice) for choice in combinations(values, order))


def ratio(values, order):
    return elementary(values, order) / elementary(values, order - 1)


def partials(values, order):
    top = elementary(values, order)
    bottom = elementary(values, order - 1)
    derivatives = []
    for i in range(len(values)):
        others = values[:i] + values[i + 1:]
        derivatives.append((elementary(others, order - 1) * bottom
                            - top * elementary(others, order - 2)) / bottom ** 2)
    return derivatives


def show(label, value):
    print(f"{label} = {value}（约 {float(value):.10f}）")


def run():
    print("python -I -B -OO -X utf8 quantitative_rigidity.py")
    print("所有判定用有理数；小数近似只用于显示。")
    a, b = F(13, 6), F(13, 12)
    original = [F(2), F(2), F(1), F(1)]
    target = [a, a, b, b]
    price = partials(target, 3)
    check(ratio(original, 3) == F(12, 13), "原尺度")
    check(ratio(target, 3) == 1 and sum(target) == F(13, 2), "尺度")
    check(price == [F(17, 169)] * 2 + [F(44, 169)] * 2, "切平面")
    check(sum(c * v for c, v in zip(price, target)) == 1, "齐次")
    exact_gap, general_gap = F(".001"), F(".00001")
    check(general_gap / sum(target) == F(1, 650000), "任意点数扣减")
    show("原尺度五点上界", (1 - exact_gap) * ratio(original, 3))
    show("原尺度任意点数上界", (1 - general_gap) * ratio(original, 3))

    length = a + b
    separation = 2 * length ** 3 / (length ** 2 + 2 * a * b) ** 2
    check(separation > F(".29"), "切线强度")
    check(general_gap < F(".006") ** 2 * F(".29"), "谱对和")
    check((length ** 2 + 2 * (a + F(".006")) * (b + F(".006"))) < 16, "分母")
    price_shift = 2 * (price[3] - price[0]) * F(".006")
    check(price_shift + general_gap < F(".002"), "V 偏移")
    check(2 * (b - F(".006")) - F("1.002") > 1, "组内系数")
    tolerance = F(".014")
    check((1 / F(".29") + 16) * general_gap < tolerance ** 2, "窄谱带")
    lower, upper = F("1.069"), F("2.181")
    check(a + tolerance < upper and b - tolerance > lower, "谱首尾")
    show("成对切线强度", separation)

    r = F(1, 4)
    compressed = [a, b, b]
    value = r * (sum(target) - sum(compressed)) + r * (1 - r) * ratio(compressed, 2) \
        + ratio(compressed, 3)
    gradients = [-r + r * (1 - r) * u + v
                 for u, v in zip(partials(compressed, 2), partials(compressed, 3))]
    check(gradients == [-r + F(3, 16) * F(3, 16) + F(1, 25)]
          + [-r + F(3, 16) * F(7, 16) + F(4, 25)] * 2, "压缩切线")
    small_mass_upper = value - tolerance * sum(gradients)
    minimum_v, maximum_v = F(".998"), F("1.002")
    check(max(gradients) < 0 and small_mass_upper < F("1.232")
          < F("1.247") < (1 + r) * minimum_v, "权重下界")
    show("小权 Φ 上界", small_mass_upper)

    angle = F(1, 64)
    check(angle < r and minimum_v < lower and angle ** 2 * maximum_v < lower, "旋转可行")
    bound = ((1 + angle ** 2) * exact_gap + angle ** 2
             * (maximum_v + upper + (1 + angle ** 2) * max(price) * upper))
    mixed = bound / (2 * angle * (1 - max(price)))
    check(mixed < F(".09"), "混合项")
    increase = F(".004")
    check(F(".09") ** 2 / (minimum_v + lower) < increase, "正谱增量")
    check(F(".09") / (minimum_v + lower) < F(".044"), "负方向偏角")
    check(1 - F(".044") ** 2 > F(".99") ** 2 and F(".99") * r - F(".044") > F(".20"),
          "负根向量坐标")
    check(F(".994") < 1 / (maximum_v + increase)
          and 1 / minimum_v < F("1.006"), "逆负根")
    check(F(".455") < 1 / (upper + increase) and 1 / lower < F(".94"), "逆正谱")
    check(4 * F(".455") - F("1.01") > 0
          and 2 / (a - tolerance) + 2 / (b - tolerance) - F(".99") < F("1.82"),
          "逆矩阵迹")
    show("混合向量范数上界", mixed)

    halfwidth = F(".7")
    check(max(F(".70") - F(".455"), F(".94") - F(".70")) < F(".25"), "正谱近标量")
    check(1 - halfwidth ** 2 > F(".7") ** 2, "盒宽余弦")
    check((F(".99") + F(".70")) * F(".7") * F(".20") > F(".25") * halfwidth,
          "盒内负根向量正性")
    check(1 / (a - tolerance) < F(".47") and 1 / (b - tolerance) < F(".94"), "逆谱分组")
    total_factor = elementary([F(".47")] * 2 + [F(".94")] * 2, 2) / minimum_v
    check(total_factor < F("2.9"), "主子式总和")
    individual = F("2.9") * exact_gap / halfwidth ** 2
    check(individual < F(".006"), "盒内逐个主子式")
    diagonal = (F(".455") ** 2 - 4 * F(".006")) / F("1.82")
    check(diagonal > F(".10"), "正对角")
    check(F(".10") ** 2 - F(".006") > F(".06") ** 2, "绝对值差分母")
    pair_error = F(".006") / F(".16")
    check(2 * pair_error < F(".455"), "三角拼接")
    check(4 * pair_error == F(".15") < (F(".20") + F(".99")) * F(".20"), "同号")
    show("二阶主子式总和系数上界", total_factor)
    show("第一次逐个主子式上界", individual)
    show("逆矩阵对角下界", diagonal)

    op_factor = F("2.9") / F(".20")
    first = max(increase / b ** 2, F(".006")) + op_factor * exact_gap
    second = max((tolerance + increase) / (lower * b), F(".006")) + op_factor * general_gap
    check(first < F(".021") and second < F(".017"), "拼接后的谱误差")
    check(max(F(".021"), F(".017")) * F(13, 6) < F(".05"), "落入禁区")
    check(F(13, 6) - F(".05") > 2 and F(13, 6) + F(".05") < F("2.3"), "负根范围")
    positive = F(".4") * 2 * (F("1.3") + 2) * (F(".25") * F(".65")) ** 2 / F("1.7") ** 4
    negative = F(".1") * F(".05") ** 2 * F("1.10") ** 2 * (
        2 * (F("1.05") + F("2.3")) / F(".95") ** 4
        + 2 * (F("2.05") + F("2.3")) / F("1.95") ** 4)
    check(positive > F(".008") > F(".003") > negative, "谷峰禁区")
    show("甲谱误差上界", first)
    show("乙谱误差上界", second)
    show("谷峰正面积下界", positive)
    show("谷峰负面积上界", negative)
    print("全部有理不等式通过。")


if __name__ == "__main__":
    run()
