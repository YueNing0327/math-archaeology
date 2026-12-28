"""只复核新增不等式。前提见double_energy.py 与projection_regression.md。"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from double_energy import prices, TARGET
from verify_correlation import require


# 数值单位统一放大 10^6。表的每行：gamma 千分点起止、d 上限乘 100；
# 后续各组等分 d 区间。每组记录 (100 r'3/r3,1000 r'1/r1,2 omega,1024 B,1024 C)。
BOXES = [
    (0, 10, 8410, (190, 283, 12, 7215, 3823), (220, 239, 12, 9742, 5439), (230, 228, 10, 11792, 6880)),
    (10, 20, 7765, (180, 303, 10, 7988, 4272), (210, 252, 9, 10571, 6043), (220, 239, 9, 11808, 6786)),
    (20, 30, 7119, (170, 327, 9, 8232, 4404), (190, 283, 7, 10772, 6122), (200, 266, 6, 12404, 7184), (210, 252, 3, 16256, 9656)),
    (30, 35, 6471, (160, 357, 7, 8582, 4795), (170, 327, 7, 10076, 5550), (180, 303, 6, 11154, 6335), (190, 283, 4, 13536, 7920), (200, 266, 4, 14078, 8319), (210, 252, 2, 17448, 10388)),
    (35, 40, 6147, (150, 394, 7, 9038, 4903), (170, 327, 6, 10617, 5980), (180, 303, 6, 11046, 6289), (190, 283, 5, 12874, 7421), (190, 283, 3, 14850, 8703), (200, 266, 0, 17910, 10875)),
    (40, 45, 5822, (150, 394, 6, 10136, 5580), (160, 357, 5, 10768, 6144), (180, 303, 5, 12118, 6955), (180, 303, 4, 13456, 7744), (190, 283, 3, 14824, 8692), (200, 266, 0, 17910, 10875)),
    (45, 50, 5497, (150, 394, 6, 10136, 5580), (160, 357, 4, 12012, 6902), (170, 327, 4, 11939, 6969), (180, 303, 3, 14238, 8303), (180, 303, 0, 17412, 10368), (190, 283, 0, 18004, 10752)),
    (50, 60, 5172, (150, 394, 4, 11194, 6457), (170, 327, 3, 12987, 7645), (180, 303, 2, 14315, 8564), (180, 303, 0, 17412, 10368)),
    (60, 90, 4520, (150, 394, 2, 13912, 8108), (160, 357, 0, 16452, 9760), (170, 327, 0, 17646, 10359)),
    (90, 140, 2557, (130, 508, 0, 16284, 9550), (140, 443, 0, 15560, 9252), (150, 394, 0, 15864, 9436)),
]
A = Q(117153, 50)
G = 493
Z = 1990
T = 1000


def check_box(old, reciprocal, parameters, gamma_range, slack_range):
    third, first, twice_omega, numerator_b, numerator_c = parameters
    omega = Q(twice_omega, 2)
    B = Q(numerator_b, 1024)
    C = Q(numerator_c, 1024)
    require(B > 0 and C >= 0 and omega >= 0)
    r = [1000 * x for x in reciprocal]
    r[0] = first * reciprocal[0]
    r[2] = 10 * third * reciprocal[2]
    new = prices(r)
    # 保持除第三项以外的各项不低于所需价格。额外零谱的切面价格也要能付。
    rho = max(b / a for i, (a, b) in enumerate(zip(old, new)) if i != 2)
    moment = sum(r)
    pairs = (moment ** 2 - sum(x ** 2 for x in r)) // 2
    triples = (moment ** 3 - 3 * moment * sum(x ** 2 for x in r)
               + 2 * sum(x ** 3 for x in r)) // 6
    inactive = 1 - Q(moment * triples, pairs ** 2)
    price = new[2]
    require(1 > rho >= inactive >= new[0])
    require(rho * old[1] > price > rho * old[2])

    # 对每条轴用 2x2 配方。无需输入实际正交轴，也不需要计算其平方根。
    bound = []
    for h in [Q(1)] + old:
        weight = 1 / (price - rho * h)
        require(B + weight * (1 - h) > 0)
        bound.append(weight + omega * h
                     - (weight + C) ** 2 * (1 - h) / (B + weight * (1 - h)))
    J = min(bound)
    lower = []
    for gamma in gamma_range:
        gap = T*T + 2*T*Z + rho*Z*Z*gamma - rho*A*A - (1-rho)*G*G
        require(gap > 0)
        for d in slack_range:
            # 余量对 w0 的二次式在整条实轴上的最小值。
            value = (J - B - omega * gamma + 2*C*(1 + (T+d)/Z)
                     + 4*d*T/gap - 4*rho*A*A*d*d/gap**2
                     - A*A*(C/Z + 2*d/gap)**2/B)
            require(value > Q(81206, 10**8))
            lower.append(value)
    return min(lower)


def verify():
    require(A * 10**6 == TARGET)
    r = json.loads((HERE / 'double_energy.json').read_text('ascii'))['reciprocal']
    old = prices(r)
    require(A*A < T*T + 2*T*2245)
    require(465883 + 12*2245 < G*1000)
    edge = 0
    minima = []
    for start, end, cap, *cases in BOXES:
        lo, hi, ceiling = Q(start, 1000), Q(end, 1000), Q(cap, 100)
        require(lo == edge and hi > lo and len(cases) > 0 and ceiling > 0)
        require((Z + T + ceiling)**2 > A*A + Z*Z*(1-lo))
        for j, parameters in enumerate(cases):
            slack = (j * ceiling / len(cases), (j+1) * ceiling / len(cases))
            minima.append(check_box(old, r, parameters, (lo, hi), slack))
        edge = hi
    require((Z + T)**2 > A*A + Z*Z*(1-edge))
    print('boxes', len(minima), 'corners', 4 * len(minima))
    print('minimum slack >', min(minima) * 10**8 // 1, '/ 10^8')
    print('projected cutoff', Z, '/ 10^6')


if __name__ == '__main__':
    verify()
