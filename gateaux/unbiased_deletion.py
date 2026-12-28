from itertools import combinations
from math import cos, fsum, hypot, pi, sqrt
from random import Random


tolerance = 2.0e-11
largest_residual = 0.0
checks = 0


def check(condition, context):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(context)


def close(left, right, context):
    global largest_residual
    residual = abs(left - right)
    largest_residual = max(largest_residual, residual)
    check(residual <= tolerance, (context, left, right))


def dot(left, right):
    return fsum(a * b for a, b in zip(left, right))


def normalize(weights):
    total = fsum(weights)
    return [weight / total for weight in weights]


def matrix_vector(matrix, vector):
    return [dot(row, vector) for row in matrix]


def quadratic(matrix, vector):
    return dot(vector, matrix_vector(matrix, vector))


def delete_one(probability):
    active = [i for i, value in enumerate(probability) if value > 0.0]
    size = len(active)
    if size == 2:
        return [(probability[i], [float(j == i) for j in range(len(probability))])
                for i in active], 1.0, [0.0] * len(probability)
    check(size >= 3, "删点数目")
    x = [sqrt(value) for value in probability]
    complementary = [fsum(probability[j] for j in active if i != j)
                     for i in range(len(probability))]

    def roots(parameter):
        return [c / (hypot(parameter * value / 2, sqrt(c)) + parameter * value / 2)
                if value > 0 else 0.0 for c, value in zip(complementary, x)]

    left, right = 0.0, float(size)
    while True:
        y = roots(right)
        if dot(y, y) <= 1:
            break
        right *= 2
    for _ in range(75):
        mid = (left + right) / 2
        y = roots(mid)
        if dot(y, y) > 1:
            left = mid
        else:
            right = mid
    parameter = (left + right) / 2
    y = roots(parameter)
    overlap = dot(x, y)
    scale = parameter + overlap
    close(dot(y, y), 1, "根归一")
    close(parameter * overlap, size - 2, "求和关系")
    check(scale >= size - 1 - tolerance, "尺度")
    overlap_upper = fsum(x) / sqrt(size)
    check(overlap <= overlap_upper + tolerance, "反序上界")
    correction = [a * b - overlap * p for a, b, p in zip(x, y, probability)]
    law = []
    for i in active:
        vector = [0.0 if j == i else
                  ((parameter + x[i] / y[i]) * p + x[j] * y[j]) / scale
                  for j, p in enumerate(probability)]
        law.append((y[i] ** 2, vector))
    return law, scale, correction


def check_law(probability, law, support):
    close(fsum(mass for mass, _ in law), 1.0, "概率归一")
    for mass, vector in law:
        check(mass > 0 and min(vector) >= 0, "非负")
        check(sum(value > 0 for value in vector) == support, "支撑")
        close(fsum(vector), 1.0, "每份总量")
    for i, target in enumerate(probability):
        close(fsum(mass * vector[i] for mass, vector in law), target, "无偏")


def check_one_step(probability):
    law, scale, correction = delete_one(probability)
    size = len(probability)
    check_law(probability, law, size - 1)
    for i, first in enumerate(probability):
        for j, second in enumerate(probability):
            covariance = fsum(mass * (vector[i] - first) * (vector[j] - second)
                              for mass, vector in law)
            target = (float(i == j) * first - first * second
                      - correction[i] * correction[j]) / scale ** 2
            close(covariance, target, "协方差恒等式")


def full_law(probability, support):
    law = [(1.0, probability)]
    for _ in range(len(probability) - support):
        law = [(previous * mass, vector) for previous, point in law
               for mass, vector in delete_one(point)[0]]
    check_law(probability, law, support)
    return law


def evaluate(probability, support, gram):
    size = len(probability)
    law = full_law(probability, support)
    maximum_squared = max(gram[i][i] for i in range(size))
    mean_squared = quadratic(gram, probability)
    variance = fsum(probability[i] * gram[i][i] for i in range(size)) - mean_squared
    coefficient = (size - support) / (support * (size - 1))
    raw_bound = mean_squared + coefficient * variance
    _, scale, correction = delete_one(probability)
    next_factor = (size - 1) * (support - 1) / (support * (size - 2))
    refined = raw_bound - next_factor * (
        (1 / (size - 1) ** 2 - 1 / scale ** 2) * variance
        + quadratic(gram, correction) / scale ** 2)
    samples = [(mass, point, matrix_vector(gram, point)) for mass, point in law]
    before = fsum(mass * dot(point, values) for mass, point, values in samples)
    check(before <= refined + tolerance and refined <= raw_bound + tolerance, "递推修正")
    centers = [fsum(mass * point[i] * values[i] for mass, point, values in samples) / p
               for i, p in enumerate(probability)]
    shifted = []
    adjustment = 0.0
    for mass, point, values in samples:
        difference = [a - b for a, b in zip(values, centers)]
        adjustment += mass * dot(point, [value ** 2 for value in difference])
        vector = [value * (1 - delta / (2 * maximum_squared))
                  for value, delta in zip(point, difference)]
        check(min(vector) >= -tolerance, "校正非负")
        shifted.append((mass, vector))
    for i, target in enumerate(probability):
        close(fsum(mass * vector[i] for mass, vector in shifted), target, "校正无偏")
    after = fsum(mass * quadratic(gram, vector) for mass, vector in shifted)
    certificate = before - 3 * adjustment / (4 * maximum_squared)
    check(after <= certificate + tolerance, "校正二阶界")
    if min(probability) == max(probability):
        close(before, raw_bound, "均匀二阶矩")
        row_variances = []
        for i, row in enumerate(gram):
            others = row[:i] + row[i+1:]
            center = fsum(others) / (size - 1)
            row_variances.append(fsum((value - center) ** 2 for value in others) / (size - 1))
        close(adjustment, (support - 1) * (size - support) / (support ** 2 * (size - 2))
              * fsum(row_variances) / size, "非对角行方差")
    return len(law), raw_bound, refined, before, adjustment, certificate, after


def check_symmetric_formula(probability, support, diagonal_gap, off_diagonal):
    size = len(probability)
    ordered = sorted(probability, reverse=True)
    for count in range(support):
        cut = fsum(ordered[count:]) / (support - count)
        if ordered[count] <= cut:
            break
    weights = [max(p, cut) for p in probability]
    inclusion = [min(1, p / cut) for p in probability]
    close(fsum(inclusion), support, "入选概率之和")
    value = off_diagonal + diagonal_gap * dot(weights, probability)
    # 用随机平移等距格点构成边际概率，把每个断点之间的区间精确枚举。
    ends = [fsum(inclusion[:i]) for i in range(size + 1)]
    cuts = sorted({0.0, 1.0} | {end % 1 for end in ends})
    law = []
    for low, high in zip(cuts, cuts[1:]):
        if high - low < 1.0e-14:
            continue
        offset = (low + high) / 2
        selected = [i for i in range(size)
                    if any(ends[i] <= offset + j < ends[i+1] for j in range(support))]
        point = [weight if i in selected else 0.0 for i, weight in enumerate(weights)]
        close(off_diagonal + diagonal_gap * dot(point, point), value, "对称构造")
        law.append((high - low, point))
    check_law(probability, law, support)
    # 在每个 k 子空间上用逆 Gram 验证逐项支配证书的范数；
    # 原证书只要求在正锥上成立，不能直接加强成整个子空间。
    dual = [(off_diagonal + diagonal_gap * weight) / sqrt(value) for weight in weights]
    majorant = sorted(dual, reverse=True)[:support]
    for subset in combinations(range(size), support):
        restricted = sorted([dual[i] for i in subset], reverse=True)
        check(all(a <= b + tolerance for a, b in zip(restricted, majorant)), "支配证书")
        inverse_norm = (dot(majorant, majorant) - off_diagonal * fsum(majorant) ** 2
                        / (diagonal_gap + support * off_diagonal)) / diagonal_gap
        close(inverse_norm, 1.0, "对称下界证书")
    close(dot(probability, dual), sqrt(value), "对称上下界相合")
    return sqrt(value)


def run():
    random = Random(151907)
    step_tests = 0
    for size in [2, 3, 4, 5, 8, 9, 12, 17, 32, 64]:
        for weights in [[1.0] * size, list(range(1, size + 1)),
                        [1] + [1.0e-7] * (size - 1),
                        [10 ** random.uniform(-6, 0) for _ in range(size)]]:
            check_one_step(normalize(weights))
            step_tests += 1
    print(f"一步：{step_tests} 组，2 至 64 个坐标；含均匀、斜坡、集中特例、跨量级随机权。")
    print("多步列：路径数，原二阶界，首步修正界，实际二阶矩，A，校正二阶界，校正实际二阶矩。")
    for size, support in [(4, 1), (5, 2), (6, 3), (7, 5), (9, 7)]:
        points = [[random.uniform(-1, 1) for _ in range(4)] for _ in range(size)]
        gram = [[dot(first, second) for first in points] for second in points]
        for weights in [[1] * size, list(range(1, size + 1))]:
            values = evaluate(normalize(weights), support, gram)
            name = "均匀" if weights[-1] == 1 else "斜坡"
            print(f"{size}取{support} {name}：", values[0],
                  " ".join(f"{value:.10f}" for value in values[1:]))
    regular = [[1.0 if i == j else -0.125 for j in range(9)] for i in range(9)]
    circular = [[cos(2 * pi * (i - j) / 9) for j in range(9)] for i in range(9)]
    uniform = [1 / 9] * 9
    result = evaluate(uniform, 7, regular)
    close(result[-1], 1 / 28, "正单形等号")
    print(f"九取七正单形：C = {sqrt(result[-1]):.12f}，C² = 1/28。")
    result = evaluate(uniform, 7, circular)
    close(result[4], 12 / 343 * 27 / 64, "正九边形方差")
    for residue in range(3):
        triple = [1 / 3 if i % 3 == residue else 0.0 for i in range(9)]
        close(quadratic(circular, triple), 0, "正九边形三元组")
    print(f"正九边形：原二阶界 {result[1]:.10f}，校正二阶界 {result[-2]:.10f}，三元组精确解 0。")
    tests = 0
    for size, support in [(3, 1), (5, 3), (9, 7), (12, 6)]:
        for weights in [[1.0] * size, list(range(1, size + 1)),
                        [10 ** random.uniform(-3, 0) for _ in range(size)]]:
            for off_diagonal in [-1 / size, 0.0, 0.3]:
                check_symmetric_formula(normalize(weights), support, 1.0, off_diagonal)
                tests += 1
    print(f"对称精确式：{tests} 组；分别检验可行分解与所有 k 元支撑上的支配证书。")
    print(f"通过 {checks} 项检查。等式最大绝对残差 {largest_residual:.3e}；阈值 {tolerance:.1e}。")


if __name__ == "__main__":
    run()
