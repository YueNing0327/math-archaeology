"""平移后重定价。只验新增的有理比较，不重算前轮连续核界。"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from double_energy import prices, TARGET
from verify_correlation import require

A = Q(117153, 50)
G, Z, T = 493, 1850, 1000
ETA = Q(3, 2)


def boxes():
    rows = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    for row in rows:
        require(len(row) == 14 and all(type(a) is int for a in row))
        low, high, left, right, k3, k1, *params = row
        require(0 <= low < high and 0 <= left < right)
        g = Q(low, 10000), Q(high, 10000)
        d = Q(left, 100), Q(right, 100)
        # 两个端点各自的 (B,C,y,omega)，都以 10^-4 计。
        yield g, d, k3, k1, [[Q(a, 10000) for a in part]
                              for part in [params[:4], params[4:]]]


def cover(rows):
    # 取齐所有 gamma 分点。每个闭条内，d 从零到所需上界不能缺段。
    cuts = sorted({x for pair, *_ in rows for x in pair})
    require(cuts[0] == 0 and (Z + T)**2 > A*A + Z*Z*(1 - cuts[-1]))
    for lo, hi in zip(cuts, cuts[1:]):
        edge = 0
        for l, r in sorted(d for g, d, *_ in rows if g[0] <= lo and hi <= g[1]):
            require(l <= edge)
            edge = max(edge, r)
        require((Z + T + edge)**2 > A*A + Z*Z*(1 - lo))
    return len(cuts) - 1


def bound(old, reciprocal, g, d, k3, k1, params):
    # r'_1/r_1=k1/10^5，r'_3/r_3=k3/10^3，其余不变。
    r = [a * 100000 for a in reciprocal]
    r[0] = k1 * reciprocal[0]
    r[2] = k3 * 100 * reciprocal[2]
    new = prices(r)
    L = sum(r)
    D = (L*L - sum(t*t for t in r)) // 2
    triple = (L**3 - 3*L*sum(t*t for t in r) + 2*sum(t**3 for t in r)) // 6
    off = 1 - Q(L*triple, D**2)
    rho = max(b/a for j, (a, b) in enumerate(zip(old, new)) if j != 2)
    nu = new[2]
    require(1 > rho >= off >= new[0] and rho*old[1] > nu > rho*old[2])
    theta = T*T + 2*T*Z - (1-rho)*G*G

    def gap(gamma):
        return theta - rho*(A*A - Z*Z*gamma)

    require(theta > 0 and gap(g[0]) > 0)
    inverse = 1 + T / (2*Z + ETA * gap(g[0]) / d[1])
    minima = []
    for s, (B, C, y, omega) in enumerate(params):
        mu = s * ETA
        require(B > 0 and C >= 0)
        lower = []
        for h in [Q(1)] + old:
            k = 1/(nu - rho*h)
            require(B + k*(1-h) > 0)
            lower.append(k*(1+y)**2 + omega*h
                         - (k*(1+y)+C+mu)**2*(1-h)/(B+k*(1-h)))
        J = min(lower)
        for gamma, slack in product(g, d):
            result = (J+2*mu-B-inverse*y*y/nu-(omega+rho*mu*mu)*gamma
                      + 2*C*(1+(T+slack)/Z) - (C*A/Z)**2/B
                      - s*4*slack*slack*theta/gap(gamma)**2)
            require(result > Q(1, 1000))
            minima.append(result)
    return min(minima)


def verify():
    require(A * 10**6 == TARGET and A*A < T*T + 2*T*2245)
    require(465883 + 12*2245 < G*1000)
    r = json.loads((HERE/'double_energy.json').read_text('ascii'))['reciprocal']
    old = prices(r)
    rows = list(boxes())
    strips = cover(rows)
    margin = min(bound(old, r, *row) for row in rows)
    print('strips', strips, 'boxes', len(rows), 'tests', 8*len(rows))
    print('margin floor x 10^8', margin*10**8 // 1)
    print('cutoff x 10^6', Z)


if __name__ == '__main__':
    verify()
