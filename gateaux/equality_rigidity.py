from fractions import Fraction as F
from itertools import combinations


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*right)]
            for row in left]


def apply_matrix(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def identity(size):
    return [[F(i == j) for j in range(size)] for i in range(size)]


def inverse(matrix):
    size = len(matrix)
    rows = [a + b for a, b in zip(matrix, identity(size))]
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        divisor = rows[i][i]
        rows[i] = [a / divisor for a in rows[i]]
        for j in range(size):
            if j != i:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return [row[size:] for row in rows]


def elementary(values):
    result = [F(1)]
    for value in values:
        result = [x + value * y for x, y in zip(result + [0], [0] + result)]
    return result


def normal_form(parameter, diagonal, scale):
    return [[scale * a * b * (parameter * (i == j) - 1)
             for j, b in enumerate(diagonal)] for i, a in enumerate(diagonal)]


def interval_law(marginals, support):
    ends = [sum(marginals[:i], F(0)) for i in range(len(marginals) + 1)]
    check(min(marginals) > 0 and max(marginals) < 1 and ends[-1] == support, "边际概率")
    cuts = sorted({F(0), F(1)} | {x % 1 for x in ends})
    law = []
    for left, right in zip(cuts, cuts[1:]):
        offset = (left + right) / 2
        selected = tuple(i for i in range(len(marginals))
                         if any(ends[i] <= offset + j < ends[i + 1] for j in range(support)))
        check(len(selected) == support, "区间抽样数")
        law.append((selected, right - left))
    return law


def verify_centered_data(dual, gram, probability):
    size = len(probability)
    check(sum(probability) == 1 and min(probability) > 0, "原料概率")
    for matrix in [dual, gram]:
        check(apply_matrix(matrix, probability) == [-1] * size, "两张矩阵均值")
    left = [[v * p for v, p in zip(row, probability)] for row in dual]
    right = [[v * p for v, p in zip(row, probability)] for row in gram]
    check(multiply(left, right) == identity(size), "加权互逆")


def verify_configuration(raw, support):
    size = len(raw)
    omitted = size - support
    diagonal = [F(x) for x in raw]
    height = sum(1 / x for x in diagonal) / support
    unscaled = [(height * a - 1) / (omitted * a * a) for a in diagonal]
    scale = sum(unscaled)
    probability = [x / scale for x in unscaled]
    margins = [1 / (height * a) for a in diagonal]
    normalization = sum(v * (1 - v) for v in margins)
    check(max(probability) < F(1, 2), "质量上限")
    check(probability == [v * (1 - v) / normalization for v in margins], "边际逆解质量")
    for v, entry, p in zip(margins, diagonal, probability):
        check(entry ** 2 * scale * omitted * v ** 2 == normalization, "边际逆解形状")
        check(omitted * p * entry ** 2 * scale == (1 - v) / v, "逆谱根")
        check(1 / (omitted * p * entry ** 2 * scale) == v / (1 - v), "协方差根")
    dual = normal_form(omitted, diagonal, scale)
    inverse_diagonal = [1 / (p * d) for p, d in zip(probability, diagonal)]
    gram = normal_form(support, inverse_diagonal, 1 / (scale * omitted * support))
    verify_centered_data(dual, gram, probability)
    law = interval_law(margins, support)
    used = [F(0)] * size
    for indices, weight in law:
        coefficient = sum(probability[i] * diagonal[i] for i in indices)
        # 规范化后 d 乘 √scale，h 除以 √scale，h L_J 不变。
        mass = height * weight * coefficient
        for i in indices:
            used[i] += mass * probability[i] * diagonal[i] / coefficient
    check(used == probability, "抽样还原原料")
    # 逐个支撑验零方向，验证该支撑的唯一最佳袋。
    count = 0
    for indices in combinations(range(size), support):
        vector = [p * d if i in indices else 0
                  for i, (p, d) in enumerate(zip(probability, diagonal))]
        result = apply_matrix(gram, vector)
        check(all((result[i] == 0 if i in indices else result[i] < 0)
                  for i in range(size)), "全部支撑接触")
        count += 1
    return count, probability, dual, gram


def valley_gap(positive, parameter):
    values = sorted(positive, reverse=True)
    size = len(values) + 1
    coefficients = elementary(values + [F(-1)])
    check(coefficients[parameter] == 0, "特征多项式缺项")
    levels = [sum((-1) ** i * parameter * c / (parameter - i) * z ** (parameter - i)
                  for i, c in enumerate(coefficients) if i != parameter)
              for z in values]
    check(len(coefficients) == size + 1, "多项式次数")
    return min(levels[1::2]) - max(levels[::2])


def paired_spectrum(positive, support):
    e = elementary(positive)
    t = e[support] / e[support - 1]
    direct = valley_gap([a / t for a in positive], support)
    reciprocal = valley_gap([t / a for a in positive], len(positive) + 1 - support)
    check((direct >= 0) == (reciprocal >= 0), "两种谱判据一致")
    return direct, reciprocal


def verify_six():
    count, probability, dual, gram = verify_configuration([1] * 3 + [2] * 3, 3)
    check(count == 20 and probability == [F(1, 6)] * 6, "六取三概率")
    used = [F(0)] * 6
    for i, j, h in [(0, 1, 3), (1, 2, 4), (2, 0, 5)]:
        point = [F(0)] * 6
        point[i] = point[j] = F(1, 4)
        point[h] = F(1, 2)
        check(sum(x * y for x, y in zip(point, apply_matrix(gram, point))) == 0, "接触")
        used = [a + b / 3 for a, b in zip(used, point)]
    check(used == probability, "三袋守恒")
    expected = [[(9 if i == j else -3) if i < 3 and j < 3 else
                 (3 if i == j else 0) if i >= 3 and j >= 3 else -1
                 for j in range(6)] for i in range(6)]
    check([[x + 1 for x in row] for row in gram] == expected, "两组三角形内积")
    positive = [F(2), F(2), F(1), F(1, 2), F(1, 2)]
    for matrix in [dual, gram]:
        terms = elementary([matrix[i][i] / 4 for i in range(6)])
        check([(1 - F(i, 3)) * c for i, c in enumerate(terms)] ==
              elementary(positive + [-1]), "两张加权矩阵的谱")
    check(paired_spectrum(positive, 3) == (0, 0), "六取三谷峰")
    print("六取三：20 个支撑逐一接触。三袋还原均匀权；协方差谱 (2,2,1,1/2,1/2)，取等值 1。")


def verify_single():
    dual = [[F(0) if i == j else F(-5, 7) if i + j == 1 else F(-10, 7)
             for j in range(4)] for i in range(4)]
    probability = [F(1, 5)] * 2 + [F(3, 10)] * 2
    gram = [[value / probability[i] / probability[j] for j, value in enumerate(row)]
            for i, row in enumerate(inverse(dual))]
    verify_centered_data(dual, gram, probability)
    check(dual[0][1] * dual[2][3] != dual[0][2] * dual[1][3], "单删非正规")
    used = [F(0)] * 4
    for i in range(4):
        point = [-p * a for p, a in zip(probability, dual[i])]
        check(sum(point) == 1 and min(point) >= 0, "单删袋")
        check(apply_matrix(gram, point) ==
              [(-1 / probability[i] if i == j else 0) for j in range(4)], "单删接触")
        used = [a + probability[i] * b for a, b in zip(used, point)]
    check(used == probability, "单删无偏")
    print("单删：四个接触袋均无偏还原；交叉乘积不同，不能强行套用双删正规形。")


def run():
    print("python -I -B -OO -X utf8 equality_rigidity.py")
    verify_six()
    verify_single()
    support_count = 0
    configurations = 0
    positive_cases = negative_cases = 0
    for size in range(4, 11):
        for support in range(2, size - 1):
            raw = [size ** 2 + i for i in range(size)]
            support_count += verify_configuration(raw, support)[0]
            configurations += 1
            for entries in [[1] * (size - 1), [1, 1] + [2] * (size - 3),
                            list(range(1, size)), [2 ** i for i in range(size - 1)]]:
                gap, _ = paired_spectrum([F(x) for x in entries], support)
                if gap >= 0:
                    positive_cases += 1
                else:
                    negative_cases += 1
                if entries == [1, 1] + [2] * (size - 3) and size >= 5:
                    check(gap < 0, "双重谱禁区")
    print(f"正规形、入选边际逆解及两表根互逆：{configurations} 个 (n,k) 组合，共 {support_count} 个支撑通过有理核验。")
    print(f"协方差与逆谱的谷峰检验全部一致：可实现 {positive_cases} 组，不可实现 {negative_cases} 组。")


if __name__ == "__main__":
    run()
