from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import fsum, prod, sqrt


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def threshold(cost):
    for j in range(1, len(cost) + 1):
        level = (1 + sum(cost[:j])) / j
        if j == len(cost) or level <= cost[j]:
            break
    q = [max(F(0), level - a) for a in cost]
    check(sum(q) == 1, "投影归一")
    return q, 2 * level - sum(a * a for a in q) - 1


def verify_pyramid():
    # 坐标分别使用 1/√18、√46/6、√138/6 作单位，避免根号。
    points = [(-5, 2, 0), (-5, -1, 1), (-5, -1, -1), (18, 0, 0)]
    unit_squared = [F(1, 18), F(46, 36), F(138, 36)]
    probability = [F(6, 23)] * 3 + [F(5, 23)]
    covariance = [5, 2, 2]
    for i in range(3):
        check(sum(p * v[i] for p, v in zip(probability, points)) == 0, "均值")
        for j in range(3):
            moment = sum(p * v[i] * v[j] for p, v in zip(probability, points))
            check(moment * unit_squared[i] == (covariance[i] if i == j else 0), "协方差")
    used = [F(0)] * 4
    for i, j in combinations(range(4), 2):
        weight, ratio = (F(5, 23), F(2, 3)) if j == 3 else (F(8, 69), F(1, 2))
        used[i] += weight * ratio
        used[j] += weight * (1 - ratio)
        position = [a * ratio + b * (1 - ratio) for a, b in zip(points[i], points[j])]
        direction = [a - b for a, b in zip(points[i], points[j])]
        check(sum(w * a * b for w, a, b in zip(unit_squared, position, direction)) == 0, "垂足")
        check(sum(w * a * a for w, a in zip(unit_squared, position)) == F(8, 3), "模方")
    check(used == probability, "四种材料守恒")
    cost = [F(4, 27), F(13, 27), F(13, 27)]
    check(sum(c * a for c, a in zip(cost, covariance)) == F(8, 3), "费用")
    check(threshold(cost) == ([F(5, 9), F(2, 9), F(2, 9)], 0), "非标量临界")
    check(threshold([F(1, 4), F(1, 4), F(3, 4)]) == ([F(1, 2), F(1, 2), 0], 0),
          "不能合成的临界例")
    print("有理数：六条边的垂足、配比、均值和协方差全部相符。C₂² = V₂ = 8/3。")
    print("两种非标量代价的 2τ−Σq²−1 都为 0。")


def coefficients(positive):
    total = sum(positive)
    t = sum(x * y for x, y in combinations(positive, 2)) / total
    polynomial = [F(1)]
    for root in [*positive, -t]:
        polynomial = [x - root * y for x, y in zip([0] + polynomial, polynomial + [0])]
    missing = len(positive) - 1
    check(polynomial[missing] == 0, "缺项")
    inverse = [(2 * value / (j - missing) if j != missing else F(0))
               for j, value in enumerate(polynomial)]
    check(all((j - missing) * a == 2 * b for j, (a, b) in enumerate(zip(inverse, polynomial))),
          "恢复多项式")
    return t, inverse


def levels(positive, inverse):
    return [sum(c * value ** (j - len(positive) + 1) for j, c in enumerate(inverse))
            for value in positive]


def verify_inverse():
    count = 0
    for dim in (2, 3):
        for ascending in combinations_with_replacement(range(1, 15), dim):
            positive = [F(x) for x in reversed(ascending)]
            t, inverse = coefficients(positive)
            height = levels(positive, inverse)
            check(t > 0 and max(height[::2]) <= min(height[1::2]), "三维以内正谱")
            count += 1
    print(f"有理数：{count} 组二、三维正谱（含重根）通过缺项、反演及谷峰判据。")


def verify_gap():
    q = [F(2, 5)] * 2 + [F(1, 10)] * 2
    epsilon = F(1, 200)
    discount = epsilon ** 2 / 2
    cost = [F(67, 100) - a - discount for a in q]
    check(threshold(cost) == (q, -2 * discount), "无约束投影亏损")
    t, inverse = coefficients(q)
    height = levels(q, inverse)
    check(height[0] > height[3], "取等谱不存在")
    lower_t = (1 - sum((v + epsilon) ** 2 for v in q)) / 2
    check(lower_t > F(3, 10), "邻域负根下界")
    positive = F(1, 10) * (F(19, 200) / F(3, 10)) ** 4
    negative = epsilon ** 2 * F(31, 100) ** 2 / 100 * sum(
        2 * (end + F(3, 8)) / (end - 2 * epsilon) ** 4
        for end in (F(21, 200), F(81, 200)))
    check(positive > F(1, 1250) > F(1, 2500) > negative, "积分严格余量")
    print(f"有理数：五点 q 的 t = {t}，R(l₁)−R(l₄) = {height[0]-height[3]}。")
    print(f"邻域正面积下界 = {positive}，负面积上界 = {negative}，保证严格扣除 {discount}。")


def demonstrate_recovery():
    # 无重根的示范。用有理对分恢复 d_i，再用浮点验证 x、各正谱方向及两点袋。
    positive = [F(7), F(4), F(1)]
    t, inverse = coefficients(positive)
    height = levels(positive, inverse)
    inverse[2] = -(max(height[::2]) + min(height[1::2])) / 2

    def evaluate(point):
        return sum(c * point ** i for i, c in enumerate(inverse))

    endpoints = [F(0)] + sorted(positive) + [2 * sum(positive)]
    diagonal = []
    for left, right in zip(endpoints, endpoints[1:]):
        check(evaluate(left) * evaluate(right) < 0, "单根变号")
        for _ in range(90):
            mid = (left + right) / 2
            if evaluate(left) * evaluate(mid) <= 0:
                right = mid
            else:
                left = mid
        diagonal.append(float((left + right) / 2))
    v = [sqrt(d / 2) for d in diagonal]

    def eigenvector(value):
        raw = [a / (d - value) for a, d in zip(v, diagonal)]
        length = sqrt(fsum(z * z for z in raw))
        return [z / length for z in raw]

    x = eigenvector(-float(t))
    directions = [eigenvector(float(value)) for value in positive]
    probability = [a * a for a in x]
    rows = [[sqrt(value) * b / a for a, b in zip(x, direction)]
            for value, direction in zip(positive, directions)]
    residuals = [abs(fsum(probability) - 1)]
    for i, row in enumerate(rows):
        residuals.append(abs(fsum(p * a for p, a in zip(probability, row))))
        for j, other in enumerate(rows):
            residuals.append(abs(fsum(p * a * b for p, a, b in zip(probability, row, other))
                                 - (float(positive[i]) if i == j else 0.0)))
    radii = [a / b for a, b in zip(v, x)]
    masses = [a * b for a, b in zip(x, v)]
    check(max(masses) * 2 < fsum(masses), "圆周配对存在")
    for i, j in combinations(range(4), 2):
        ratio = radii[j] / (radii[i] + radii[j])
        squared = fsum((ratio * row[i] + (1 - ratio) * row[j]) ** 2 for row in rows)
        residuals.append(abs(squared - float(t)))
    check(max(residuals) < 1.0e-12, "恢复样例")
    print("由谱 (7,4,1) 对分恢复，d =", ", ".join(f"{d:.10f}" for d in diagonal))
    print("概率 =", ", ".join(f"{p:.10f}" for p in probability))
    print(f"取等值 {t}，均值、协方差与六边取点模方的最大绝对残差 {max(residuals):.3e}。")


if __name__ == "__main__":
    print("python -I -B -OO -X utf8 two_point_spectrum.py")
    verify_pyramid()
    verify_inverse()
    verify_gap()
    demonstrate_recovery()
