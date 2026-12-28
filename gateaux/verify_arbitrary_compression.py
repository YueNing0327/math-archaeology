"""Reproduce round 17 and verify the optional repeated-witness construction."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sparse_witness import witness, require, centered, value


def replacement(measured, target):
    """A common uniform parameter remaps labels, keeping the overlap."""
    n = len(target)
    I = range(n)
    overlap = [min(a, b) for a, b in zip(measured, target)]
    need = [b-u for b, u in zip(target, overlap)]
    cuts = {Q(0), Q(1)}
    rows = []
    for i, a in enumerate(measured):
        q = [Q(0)]*n
        q[i] = overlap[i]
        rest = a-overlap[i]
        for j in I:
            vol = min(rest, need[j])
            q[j] += vol
            need[j] -= vol
            rest -= vol
        require(rest == 0 and sum(q) == a)
        acc = Q(0)
        row = []
        for j in I:
            if q[j]:
                acc += q[j]/a
                cuts.add(acc)
                row.append((acc, j))
        rows.append(row)
    require(sum(need) == 0)
    cuts = sorted(cuts)
    for a, b in zip(cuts, cuts[1:]):
        yield b-a, [next((j for end, j in row if end > a), i)
                    for i, row in enumerate(rows)]


def repeat_test():
    n, k, L = 6, 3, 5
    I = range(n)
    G = [[int(i == j)*(1 if i < 3 else 4) for j in I] for i in I]
    p = [Q(1, n)]*n
    H = centered(G, p)
    M = max(H[i][i] for i in I)
    T = 2*n*L*L
    eta = M/L
    d = [Q(0)]*n
    bags, cache = {}, {}

    for _ in range(T):
        price = tuple(-eta*round(a) for a in d)
        if price not in cache:
            q, F, _, _, _ = witness(G, p, k, price)
            cache[price] = tuple(q)
        q = cache[price]
        bags[q] = bags.get(q, 0)+Q(1, T)
        d = [d[i]+q[i]-p[i] for i in I]
    r = [sum(w*q[i] for q, w in bags.items()) for i in I]
    require(all(r[i] == p[i]+d[i]/T for i in I))
    z2 = sum((a-b)**2 for a, b in zip(p, r))
    cheap = [Q(1, 2), 0, 0, Q(1, 4), Q(1, 4), 0]
    chi = sum((a-b)**2/b for a, b in zip(cheap, p))
    c = Q(51, 232)/chi
    diff = F-value(H, cheap)
    require(F == Q(245, 696) and diff == Q(13, 696) and chi == Q(5, 4))
    require(c*diff**2/(1+2*c*diff) == Q(2873, 47134512))
    before = sum(w*value(H, q) for q, w in bags.items())
    require(0 < z2 and before <= F+2*eta-eta*T*z2/2)
    result = {}
    for prob, labels in replacement(r, p):
        for q, w in bags.items():
            new = [Q(0)]*n
            for i in I:
                new[labels[i]] += q[i]
            key = tuple(new)
            result[key] = result.get(key, 0)+w*prob
    require(all(sum(q) == 1 and min(q) >= 0 and sum(a > 0 for a in q) <= k
                for q in result))
    require(all(w > 0 for w in result.values()) and sum(result.values()) == 1)
    require(all(sum(w*q[i] for q, w in result.items()) == p[i] for i in I))
    tv = sum(abs(a-b) for a, b in zip(p, r))/2
    after = sum(w*value(H, q) for q, w in result.items())
    require(after <= before+4*M*tv and after <= F+3*M/L)
    print('Repeated witnesses:', T, 'distinct prices:', len(cache))
    print('Labels remapped: initial positive discrepancy, final exact mass; bags:', len(result))
    print('Exact cost check <= F + 3M/L: passed; <= F:', after <= F)


def replay(name):
    path = HERE/(name+'.py')
    out = subprocess.run([sys.executable, '-I', '-B', '-OO', '-X', 'utf8', str(path)],
                         cwd=HERE, text=True, encoding='utf-8', capture_output=True)
    if out.returncode:
        raise RuntimeError(name+': '+out.stderr+out.stdout)
    require(out.stdout.splitlines() == path.with_suffix('.txt').read_text(
        encoding='utf-8-sig').splitlines())
    return 'MATCH '+name



def large_cycle():
    path = HERE/'adaptive_allocation.py'
    out = subprocess.run([sys.executable, '-I', '-B', '-OO', '-X', 'utf8',
                          str(path), '--large'], cwd=HERE, text=True,
                         encoding='utf-8', capture_output=True, check=True)
    lines = out.stdout.splitlines()
    require(lines == (HERE/'cycle_24.txt').read_text(encoding='utf-8').splitlines())
    # Independent characteristic determinant, only up to degree 12:
    # path recurrence, then add the wraparound edge and remove the mean mode.
    n, k = 24, 12
    path_polys = [[1]+[0]*k, [1, 3]+[0]*(k-1)]
    for _ in range(2, n+1):
        a, b = path_polys[-1], path_polys[-2]
        path_polys.append([a[j]+(3*a[j-1] if j else 0)-(b[j-2] if j >= 2 else 0)
                           for j in range(k+1)])
    coeff = [1]
    for j in range(1, k+1):
        v = path_polys[n][j]-(path_polys[n-2][j-2] if j >= 2 else 0)
        coeff.append(v-5*coeff[-1])
    F = Q(coeff[k], n*coeff[k-1])
    require(F == Q(60035379205, 562915954992))
    mean, loss = [Q(0)]*n, Q(0)
    for row in lines[2:]:
        mass, entries = row.split(':')
        w, q = Q(mass), list(map(Q, entries.split()))
        require(w > 0 and len(q) == n and sum(q) == 1 and min(q) >= 0)
        require(sum(v > 0 for v in q) <= k)
        mean = [x+w*y for x, y in zip(mean, q)]
        loss += w*(sum(3*q[i]**2+2*q[i]*q[i-1] for i in range(n))-Q(5, n))
    require(len(lines) == 6 and mean == [Q(1, n)]*n and Q(1, 24) < loss == Q(5, 48) < F)
    print('24->12 replay and independent cycle polynomial: four bags, E Q = p, 5/48 <', F)


if __name__ == '__main__':
    names = ['equality_rigidity', 'sparse_witness', 'rational_allocation', 'adaptive_allocation']
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(replay, names):
            print(line)
    repeat_test()
    large_cycle()
