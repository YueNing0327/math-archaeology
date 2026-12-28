"""Exact speed-limited quadratic-readout checks for clock.md. Python 3.11+.

All interval, rank and LP computations use rational numbers. For each phase
give the length, the available scalar speed, and the three ordered heights
at both endpoints. The exact LP assumes these heights are affine in time.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations, product
from math import inf

if __package__:
    from .select_rank import project, rank
else:
    from select_rank import project, rank


@dataclass(frozen=True)
class Phase:
    length: F
    speed: F
    left: tuple
    right: tuple

    def slope(self, i):
        return F(self.right[i]-self.left[i], self.length)

    def choices(self):
        # Within a phase, two hits of a trackable branch can be joined
        # along it, so the same branch need never be listed twice.
        slow = [i for i in range(3) if abs(self.slope(i)) <= self.speed]
        return [order for n in range(len(slow)+1) for order in permutations(slow, n)]


def validate(phases):
    if not phases:
        raise ValueError("No phases")
    for j, part in enumerate(phases):
        if part.length <= 0 or part.speed < 0:
            raise ValueError("Bad phase clock")
        for values in (part.left, part.right):
            if not (len(values) == 3 and values[0] < values[1] < values[2]):
                raise ValueError("Need three distinct ordered branches")
        if j and phases[j-1].right != part.left:
            raise ValueError("Broken path")


def lp_max(rows, objective):
    """Maximize c*x under A*x <= b, x >= 0. Row format: [A..., b].

    Two phases with one artificial column, exact tableau and Bland pivots.
    None denotes infeasibility. All programs used here are bounded.
    """
    n, m = len(objective), len(rows)
    if not m:
        return F(0), []
    a = [list(map(F, row[:-1])) + [F(i == j) for j in range(m)] + [F(-1), F(row[-1])]
         for i, row in enumerate(rows)]
    basic = list(range(n, n+m))
    artificial = n+m

    def subtract(i, j, scale):
        if scale:
            a[i] = [u-scale*v if v else u for u, v in zip(a[i], a[j])]

    def pivot(i, j):
        p = a[i][j]
        a[i] = [u/p if u else u for u in a[i]]
        for k in range(len(a)):
            if k != i:
                subtract(k, i, a[k][j])
        basic[i] = j

    def solve():
        while True:
            enter = next((j for j, x in enumerate(a[-1][:-1]) if x < 0), None)
            if enter is None:
                return a[-1][-1]
            cand = [(a[i][-1]/a[i][enter], b, i) for i, b in enumerate(basic)
                    if a[i][enter] > 0]
            if not cand:
                raise ArithmeticError("Unexpected unbounded LP")
            pivot(min(cand)[2], enter)

    worst = min(range(m), key=lambda i: a[i][-1])
    if a[worst][-1] < 0:
        a.append([F(0)]*artificial+[F(1), F(0)])
        pivot(worst, artificial)
        if solve() != 0:
            return None
        a.pop()
        if artificial in basic:
            i = basic.index(artificial)
            j = next((j for j in range(artificial) if a[i][j]), None)
            if j is not None:
                pivot(i, j)
            else:
                a.pop(i)
                basic.pop(i)
    for row in a:
        row.pop(artificial)
    a.append([-F(x) for x in objective]+[F(0)]*(m+1))
    for i, j in enumerate(basic):
        subtract(-1, i, a[-1][j])
    best = solve()
    vector = [F(0)]*n
    for i, j in enumerate(basic):
        if j < n:
            vector[j] = a[i][-1]
    assert all(x >= 0 for x in vector)
    assert all(sum(x*y for x, y in zip(row, vector)) <= row[-1] for row in rows)
    assert sum(x*y for x, y in zip(objective, vector)) == best
    return best, vector


def exact_duration(phases, start=0, end=2):
    """Minimum time in rank three, or (infinity,[]) if infeasible.

    The certificate is a list of (branch index, entry time, exit time).
    Interpolate successive endpoints at constant rate in the budget clock.
    """
    validate(phases)
    total = sum(p.length for p in phases)
    y0, y1 = phases[0].left[start], phases[-1].right[end]
    budget = sum(p.length*p.speed for p in phases)
    if abs(y1-y0) > budget:
        return inf, []
    best, plan = F(0), []
    for sequence in product(*(p.choices() for p in phases)):
        # Use the two monotone coordinates budget +/- height and time.
        n = 2*sum(map(len, sequence))
        if n == 0:
            continue
        points = [(None, (0, y0, -y0), (0, 0, 0))]
        objective = [-1, 1]*(n//2)
        rows, tags = [], []
        time = space = F(0)
        for phase, labels in zip(phases, sequence):
            for label in labels:
                slope = phase.slope(label)
                intercept = phase.left[label]-time*slope
                offset = space-time*phase.speed
                for _ in range(2):
                    idx = len(points)-1
                    points.append((idx, (0, offset+intercept, offset-intercept),
                                   (1, phase.speed+slope, phase.speed-slope)))
                    for factor, rhs in ((-1, -time), (1, time+phase.length)):
                        row = [0]*n+[rhs]
                        row[idx] = factor
                        rows.append(row)
                tags.append(label)
            time += phase.length
            space += phase.length*phase.speed
        points.append((None, (total, budget+y1, budget-y1), (0, 0, 0)))
        for (i, h, u), (j, g, v) in zip(points, points[1:]):
            for k in range(3):
                row = [0]*n+[g[k]-h[k]]
                if i is not None:
                    row[i] = u[k]
                if j is not None:
                    row[j] = -v[k]
                rows.append(row)
        answer = lp_max(rows, objective)
        if answer and answer[0] > best:
            best, x = answer
            plan = [(tag, lo, hi) for tag, lo, hi in zip(tags, x[::2], x[1::2])
                    if hi > lo]
    return total-best, plan


def merge(intervals):
    answer = []
    for a, b in sorted(intervals):
        if not answer or a > answer[-1][1]:
            answer.append((a, b))
        elif b > answer[-1][1]:
            answer[-1] = answer[-1][0], b
    return answer


def optimistic_grid(heights, clock, step, margin, start=0, end=2):
    """Certified lower bound on rank-three time from a thickened contact grid.

    clock: cumulative scalar travel budgets at the grid points, starting at
    zero. margin >= step * (maximum height Lipschitz constant + maximum
    scalar speed). Exact arrays assumed here.
    """
    n = len(heights)-1
    y0, y1 = heights[0][start], heights[-1][end]
    states = {0: [(y0, y0)]}
    for j in range(n):
        reward = [(x-margin, x+margin) for x in heights[j]]
        delta = clock[j+1]-clock[j]
        assert delta >= 0
        new = {}
        for hits, intervals in states.items():
            for lo, hi in intervals:
                new.setdefault(hits, []).append((lo-delta, hi+delta))
                for a, b in reward:
                    if max(a, lo) <= min(b, hi):
                        new.setdefault(hits+1, []).append(
                            (max(a, lo)-delta, min(b, hi)+delta))
        states = {k: merge(v) for k, v in new.items()}
    scores = [k for k, intervals in states.items() if any(a <= y1 <= b for a, b in intervals)]
    return (n-max(scores))*step if scores else inf


def heights(h):
    return -h, h, 3*h


def matrix(h, w):
    return [[h, 0, w-2*h], [0, -2*h-2*w, 0], [w-2*h, 0, h]]


def example(b, c):
    assert c*c-b*b == F(35, 16)
    return (Phase(F(2), b, heights(F(1)), heights(F(3))),
            Phase(F(2), c, heights(F(3)), heights(F(7, 2))))


def formula(b, c):
    if b < F(247, 92):
        return inf
    early = 2/(b-1)
    if c < F(15, 4):
        last = (2*b+2*c-F(19, 2))/(b-1)
        return early+4-last
    late = early+6/(c-F(3, 4))
    if b < 5:
        return late
    return min(late, 4/(b-3))


def both_speeds(diff):
    total = F(35, 16)/diff
    return (total-diff)/2, (total+diff)/2


def print_schedule(b, c):
    phases = example(b, c)
    actual, plan = exact_duration(phases)
    assert actual == formula(b, c), (b, c, actual, formula(b, c))
    contacts = ', '.join(f"{i+1}:[{a},{z}]" for i, a, z in plan)
    print(f"b={b}, c={c}: rank 3 time {actual}; contacts {contacts or 'none of positive length'}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for h in (F(1), F(9, 5), F(3), F(7, 2)):
        for w in (F(0), -h, h, 3*h, -3*h, F(5)):
            a = matrix(h, w)
            assert project(a) == [h, 0, -6*h, 0, h]
            assert rank(a) == (2 if w in heights(h) else 3)
    for diff in [F(2, 5), F(35, 92), F(5, 16), F(1, 4), F(1, 5), F(1, 6)]:
        print_schedule(*both_speeds(diff))
    b, c = F(17, 4), F(9, 2)
    assert formula(b, c) == F(144, 65)
    assert 2+(10-2*b)/(c-F(3, 4)) == F(12, 5)
    # Certify and bracket the unique crossover without approximating c.
    def early_beats_late(x):
        return (3*(x-1)*(x-3)/(x+1)+F(3, 4))**2 > x*x+F(35, 16)
    lo, hi = F(5), F(6)
    for _ in range(32):
        mid = (lo+hi)/2
        if early_beats_late(mid):
            hi = mid
        else:
            lo = mid
    assert early_beats_late(hi) and not early_beats_late(lo)
    print(f"Crossover in [{lo}, {hi}]")
    last = F(0)
    for n in (8, 16, 32, 64, 128):
        step = F(4, n)
        times = [j*step for j in range(n+1)]
        values = [heights(1+t if t <= 2 else 3+(t-2)/4) for t in times]
        budgets = [b*min(2, t)+c*max(0, t-2) for t in times]
        lower = optimistic_grid(values, budgets, step, (3+c)*step)
        assert last <= lower <= formula(b, c)
        print(f"Grid n={n}: rank 3 time >= {lower}")
        last = lower
    # Degeneracy: zero residual speed can still allow a constant branch.
    flat = (Phase(F(1), F(0), (-2, 0, 2), (-1, 0, 3)),)
    assert exact_duration(flat, 1, 1)[0] == 0
    assert exact_duration(flat, 0, 2)[0] == inf
    print("PASS: exact rank, rational LP, moving branches, and grid lower bounds.")


if __name__ == "__main__":
    main()
