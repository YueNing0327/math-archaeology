from itertools import combinations, combinations_with_replacement
from math import gcd, lcm


def verify(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def divisors(size):
    return [d for d in range(1, size + 1) if size % d == 0]


def order_support(signs):
    # 精确的本原根能量，不计算任何复近似值。
    size = len(signs)
    energies = {}
    for d in divisors(size):
        folded = [sum(signs[i::d]) for i in range(d)]
        energy = d * sum(x * x for x in folded)
        energy -= sum(value for e, value in energies.items() if d % e == 0)
        verify(energy >= 0, ("负能量", size, d, energy))
        energies[d] = energy
    verify(sum(energies.values()) == size * sum(x * x for x in signs), "Parseval")
    return {order for order, value in energies.items() if value > 0}


def admissible(r):
    return r >= 2 and (r % 2 == 0 or len(divisors(r)) > 2)


def construct(r):
    if r % 2 == 0:
        subword = [1] * (r // 2) + [-1] * (r // 2)
    else:
        d = divisors(r)[1]
        verify(1 < d < r, "不是奇合数")
        subword = []
        for j in range(2 * r):
            if j % d in (0, 1):
                value = 1 if j % d == 0 else -1
                if j % r in (0, 1):
                    value = -value
            else:
                value = (-1) ** j
            subword.append(value)
    return [sign for sign in subword for _ in range(2)]


def verify_constructions(limit):
    count = 0
    for r in range(2, limit + 1):
        if not admissible(r):
            continue
        signs = construct(r)
        verify(set(signs) == {-1, 1}, "二值")
        original = order_support(signs)
        squared = {d // gcd(d, 2) for d in original}
        subword_support = order_support(signs[::2]) | order_support(signs[1::2])
        verify(squared == subword_support, "支撑折叠")
        verify(1 not in squared and max(squared) == r, ("目标角", r))
        verify(lcm(*original) == len(signs) == lcm(4, 2 * r), ("最小周期", r))
        if r == 9:
            verify(squared == {2, 3, 6, 9}, "九阶例")
            print("r=9 的 18 项子列：", "".join("+" if x > 0 else "-" for x in signs[::2]))
            print("平方后非零频率的阶：", sorted(squared))
        count += 1
    print(f"分母不超过 {limit}：{count} 个合法分母的构造全部通过。")


def balanced_types(size):
    # 每串和整体翻号的支撑相同；只枚举首项为 +1 的代表元。
    factors = divisors(size)
    masks = {d: [sum(1 << j for j in range(i, size, d)) for i in range(d)]
             for d in factors}
    proper = {d: [e for e in factors if d % e == 0 and e < d] for d in factors}
    observed = set()
    count = 0
    for rest in combinations(range(1, size), size // 2 - 1):
        positive = 1 + sum(1 << i for i in rest)
        energies = {}
        for d in factors:
            folded_squared = sum((2 * (positive & mask).bit_count() - size // d) ** 2
                                 for mask in masks[d])
            energies[d] = d * folded_squared - sum(energies[e] for e in proper[d])
        support = [d for d in factors if energies[d] > 0]
        verify(energies[1] == 0 and min(energies.values()) >= 0, "平衡及能量")
        verify(sum(energies.values()) == size * size, "总能量")
        observed.add((lcm(*support), max(support)))
        count += 1
    return observed, count


def exhaustive(limit):
    total = 0
    for size in range(2, limit // 2 + 1, 2):
        observed, tested = balanced_types(size)
        total += tested
        positive = set()
        primitive = set()
        for (a, b), (c, d) in combinations_with_replacement(sorted(observed), 2):
            r = max(b, d)
            period = 2 * lcm(a, c)
            positive.add(r)
            if period == 2 * size:
                primitive.add(r)
            upper_period = 2 * lcm(*(j for j in range(2, r + 1) if admissible(j)))
            verify(period % lcm(4, 2 * r) == 0 and upper_period % period == 0,
                   ("最小周期范围", r, period))
        predicted = {r for r in divisors(size) if admissible(r)}
        verify(positive == predicted, ("声明周期", 2 * size, positive, predicted))
        print(f"周期 {2 * size:2d}：正角分母 {sorted(positive)}；最小周期恰为此值 {sorted(primitive)}")
    print(f"穷举 {total} 个平衡子列代表元（整体翻号合并），周期范围 1 至 {limit}。")
    print("非四的倍数只可能取零角。")


if __name__ == "__main__":
    print("python -I -B -OO -X utf8 periodic_sign_angles.py")
    verify_constructions(256)
    exhaustive(40)
