from fractions import Fraction as F
from itertools import combinations


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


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


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def quadratic(matrix, vector):
    return dot(vector, matvec(matrix, vector))


def submatrix(matrix, subset):
    return [[matrix[i][j] for j in subset] for i in subset]


def determinant_two(matrix):
    return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]


def compute_data(gram, probability, norm, delta):
    check(quadratic(gram, probability) == norm * norm, "合力")
    price = [delta + val / norm for val in matvec(gram, probability)]
    matrix = [[val - price[i] * price[j] for j, val in enumerate(row)]
              for i, row in enumerate(gram)]
    check(-quadratic(matrix, probability) == (norm + delta) ** 2 - norm ** 2, "缺口")
    return price, matrix


def projective_bound(matrix, probability, scale):
    size = len(scale)
    check(dot(scale, probability) == 1 and min(scale) > 0, "质量合法")
    dual = inverse(matrix)
    sigma = -quadratic(dual, scale)
    check(sigma > 0, "切面正定")
    weights = [c / p for c, p in zip(scale, probability)]
    trace = sum(weights[i] * dual[i][i] for i in range(size))
    second = sum(weights[i] * weights[j] * determinant_two(submatrix(dual, [i, j]))
                 for i, j in combinations(range(size), 2))
    dual_scale = matvec(dual, scale)
    weighted = [a * b for a, b in zip(weights, dual_scale)]
    length_squared = dot(weighted, dual_scale)
    form = quadratic(dual, weighted)
    return (sigma * trace + length_squared) / (sigma * second + trace * length_squared - form)


def variable_unit_example():
    probability = [F(1, 4)] * 4
    points = [[F(i == j) - F(1, 4) + F(j == 0) for j in range(4)] for i in range(4)]
    gram = [[dot(a, b) for a in points] for b in points]
    price, matrix = compute_data(gram, probability, F(1), F(3, 40))
    deficit = -quadratic(matrix, probability)
    check(deficit == F(249, 1600), "待排除的量")
    fixed = projective_bound(matrix, probability, [F(1)] * 4)
    variable = [F(4, 7)] + [F(8, 7)] * 3
    changed = projective_bound(matrix, probability, variable)
    check(fixed == F(1, 6) and changed < F(".147") < deficit < fixed, "严格改进")
    for direction, target in [([0, 1, -1, 0], F(7, 32)),
                              ([0, 1, 0, -1], F(7, 32)),
                              ([F(1)] + [F(-1, 6)] * 3, changed)]:
        check(dot(direction, variable) == 0, "切方向")
        eigenvalue = quadratic(matrix, direction) / sum(
            c * x ** 2 / p for c, x, p in zip(variable, direction, probability))
        if target != changed:
            check(eigenvalue == target, "重根")
        else:
            repeated = F(7, 32)
            check(changed == (repeated ** 2 + 2 * repeated * eigenvalue)
                  / (2 * repeated + eigenvalue), "独立切向计算")
    print(f"换质量：D={deficit}；原 V₂=1/4，固定质量切界={fixed}，变质量切界={changed}。")
    print(f"变质量第三根={eigenvalue}，两种办法核验的射影上界均为 {changed}。")


def false_peak_example():
    probability = [F(1, 4)] * 4
    gram = [[F(2) if i == j else F(1, 8) if i // 2 != j // 2 else F(0)
             for j in range(4)] for i in range(4)]
    norm = F(3, 4)
    price, matrix = compute_data(gram, probability, norm, F(1, 4))
    check(price == [1] * 4 and -quadratic(matrix, probability) == F(7, 16), "候选价格")
    dual = inverse(matrix)
    expected = [[F(1, 4) if i == j else -F(2, 7) if i // 2 != j // 2 else -F(1, 4)
                 for j in range(4)] for i in range(4)]
    check(dual == expected, "逆矩阵")
    direction = [F(1), F(-1), F(0), F(0)]
    nonnegative = [F(0)] * 4
    contacts = []
    curvature = F(0)
    for subset in combinations(range(4), 2):
        removed = [i for i in range(4) if i not in subset]
        left = determinant_two(submatrix(dual, removed))
        block_inverse = inverse(submatrix(gram, subset))
        right = 1 - quadratic(block_inverse, [F(1), F(1)])
        check(left <= 0 and right >= 0 and (left == 0) == (right == 0), "支撑条件")
        if left != 0:
            continue
        contacts.append(subset)
        ray = matvec(block_inverse, [F(1), F(1)])
        restricted = [direction[i] for i in subset]
        check(min(ray) > 0 and dot(ray, restricted) == 0, "接触与切向")
        coefficient = F(2, 3)
        for i, x in zip(subset, ray):
            nonnegative[i] += coefficient * x
        curvature += coefficient * quadratic(block_inverse, restricted)
    check(contacts == [(0, 1), (2, 3)], "接触集合")
    check([norm * x for x in nonnegative] == probability, "原料守恒")
    required = quadratic(inverse(gram), direction)
    check(required == 1 and curvature == F(2, 3), "二阶违反")
    relaxed = projective_bound(matrix, probability, [F(1)] * 4)
    check(relaxed == F(11, 23), "协方差界")
    print(f"假峰：C₂=1，V₂=7/16，F₂={relaxed}；接触袋 (1,2)、(3,4) 无偏还原。")
    print(f"二阶检验：左端 {required} > 右端 {curvature}，不是局部峰。")

    moved = [F(value, 128) for value in (33, 31, 32, 32)]
    check(quadratic(gram, moved) == F(9, 16) + F(1, 4096), "扰动合力")
    first = quadratic(submatrix(gram, [0, 1]), moved[:2])
    check(first == F(1, 4) + F(1, 4096), "扰动袋一")
    check(quadratic(submatrix(gram, [2, 3]), moved[2:]) == F(1, 4), "扰动袋二")
    check(F(33 ** 2, 1025) < F(33, 32) ** 2 and F(31 ** 2, 1025) > F(".96") ** 2,
          "扰动价格夹界")
    check(2 * F(33, 32) ** 2 + 2 - F(".96") / 4 < 4 - F(1, 64), "跨组严格余量")
    # 1/2 + sqrt(x) - sqrt(x+5/16) > 1/4 等价于 sqrt(x)>1/2。
    check(first > F(1, 4), "扰动严格上升")
    print("扰动点 (33,31,32,32)/128 的差额严格超过 1/4。")


if __name__ == "__main__":
    print("python -I -B -OO -X utf8 projective_support.py")
    variable_unit_example()
    false_peak_example()
