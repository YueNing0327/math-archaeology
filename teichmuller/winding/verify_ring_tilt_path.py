"""Follow the mirror-energy ground states as the tilt changes.

Integer min-cuts generate states without reading the old champions. A second
cut certifies every change despite the intervals for the log chords. At the
end the original objective and earlier certificates can be checked separately.
Python 3.11+, standard library. No floating point decisions.
"""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as Q
from itertools import product

from verify_ring import UNIT, costs, defects
from verify_ring_next_center import Mirror, signs
from verify_winding import LOG2, Interval, require, show


def cut(unary, arcs, implications):
    """Minimize sum a_i*x_i + sum b_ij*|x_i-x_j| with x_i => x_j.

    Nodes 1..h on source side mean 1. Index 0 is fixed at zero (sink).
    Dense integer Dinic. Return a smallest minimizer and the minimum.
    """
    source = len(unary)
    n = source+1
    cap = [[0]*n for _ in range(n)]
    bias = 0
    for i, a in enumerate(unary[1:], 1):
        if a < 0:
            cap[source][i] = -a
            bias += a
        else:
            cap[i][0] = a
    for i, j, w in arcs:
        require(w >= 0, "negative arc")
        cap[i][j] += w
        cap[j][i] += w
    for i, j in implications:
        cap[i][j] += 1-bias  # empty selection is feasible
    adj = [[j for j in range(n) if cap[i][j] or cap[j][i]] for i in range(n)]
    while True:
        level = [-1]*n
        level[source] = 0
        queue = deque([source])
        while queue:
            i = queue.popleft()
            for j in adj[i]:
                if level[j] == -1 and cap[i][j]:
                    level[j] = level[i]+1
                    queue.append(j)
        if level[0] == -1:
            return [i for i in range(1, source) if level[i] != -1], bias
        ptr = [0]*n

        def send(i, flow):
            if not i:
                return flow
            while ptr[i] < len(adj[i]):
                j = adj[i][ptr[i]]
                if level[j] == level[i]+1 and cap[i][j]:
                    add = send(j, min(flow, cap[i][j]))
                    if add:
                        cap[i][j] -= add
                        cap[j][i] += add
                        return add
                ptr[i] += 1
            return 0

        while add := send(source, 1-bias):
            bias += add


class Path:
    field = Mirror.field
    log_gain = Mirror.log_gain

    def __init__(self, k):
        require(k >= 5 and k % 2, "odd k >=5")
        h = k//4
        b = (k//2)%2
        self.k, self.h, self.b = k, h, b
        w, width, _ = costs(k)
        g = [-x for x in w]
        g[0] = g[1]-int(UNIT*LOG2.lo)
        require(width <= 2 and UNIT*(LOG2.hi-LOG2.lo) < 1, "kernel precision")
        self.g = g
        self.margin = 32*k**3
        self.bits = [0]+[-1]*h
        cells = [{(s*i) % k for i in (2*j+b, 2*j+b+1) for s in (-1, 1)}
                 for j in range(h+1)]
        cells[0].add(0)
        self.cells = cells
        self.mass = [len(c) for c in cells]
        require(sum(self.mass) == len(set.union(*cells)) == k, "partition")
        kernel = [k*(g[i-1]+g[(i+1)%k]-2*g[i]) for i in range(k)]
        self.matrix = [[sum(kernel[i-j] for i in left for j in right)
                        for right in cells] for left in cells]
        require(all(sum(row) == 0 and all(a < 0 for i, a in enumerate(row) if i != j)
                    for j, row in enumerate(self.matrix)), "strict Laplacian")
        u = self.field(signs(k, self.bits))
        self.linear = [sum(u[i] for i in c) for c in cells]
        self.cuts = 0

    def slope(self, layer):
        mass = sum(self.mass[j] for j in layer)
        value = sum(self.linear[j]+sum(self.matrix[j][i] for i in layer)
                    for j in layer)
        return value, mass

    def solve(self, numerator, denominator, guard=None):
        # If guard is supplied, penalize all other nonempty layers by
        # giving them a bonus in the minimization problem.
        self.cuts += 1
        bonus = (2*self.k+1)*self.margin
        n = self.h+1
        arcs, constraints = [], []
        unary = [0]*n
        for i in range(1, n):
            unary[i] = ((self.linear[i]-self.matrix[i][0])*denominator
                        -numerator*self.mass[i])
            if guard and i not in guard:
                unary[i] -= bonus
            if self.bits[i] == 1:
                constraints.append((i, i-1))
            elif i > 1:
                constraints.append((i-1, i))
            for j in range(1, i):
                weight = -self.matrix[i][j]*denominator
                if guard and i in guard and j in guard:
                    weight -= bonus
                arcs.append((i, j, weight))
        return cut(unary, arcs, constraints)

    def next(self):
        neg = [j for j in range(1, self.h+1) if self.bits[j] < 0]
        if not neg:
            return None, None
        layer = list(range(neg[-1], self.h+1))
        for _ in range(self.h+1):
            v, m = self.slope(layer)
            trial, cost = self.solve(v, m)
            if cost == 0:
                guard = set(layer)
                require(self.solve(v, m, guard)[1] == 0, "unresolved breakpoint")
                for i in range(1, self.h+1):
                    step = int(i in guard)-int(i-1 in guard)
                    require(abs(self.bits[i]+2*step) == 1, "illegal step")
                bound = Interval(Q(v-self.margin, m*self.k*UNIT),
                                 Q(v+self.margin, m*self.k*UNIT))
                return layer, bound
            a, b = self.slope(trial)
            require(cost == a*m-b*v < 0, "min-cut value")
            layer = trial
        raise ArithmeticError("ratio step count")

    def step(self, layer):
        chosen = set(layer)
        for i in range(self.h+1):
            self.linear[i] += 2*sum(self.matrix[i][j] for j in layer)
            if i:
                self.bits[i] += 2*(int(i in chosen)-int(i-1 in chosen))


def canonical(word):
    return min(word[j:]+word[:j] for j in range(len(word)))


def as_word(sig):
    return "".join("0" if s == 1 else "1" for s in sig)


def walk(k, brute=False):
    obj = Path(k)
    records = []
    left = None
    while True:
        bits = obj.bits.copy()
        sig = signs(k, bits)
        word = as_word(sig)
        u = obj.field(sig)
        require([sum(u[i] for i in group) for group in obj.cells] == obj.linear,
                "field invariant")
        gain = obj.log_gain(u)
        layer, right = obj.next()
        if left and right:
            require(left.hi < right.lo, "mixed threshold order")
        records.append((word, gain, left, right, bits, layer))
        if layer is None:
            break
        obj.step(layer)
        left = right
    require(len(records) <= 1+obj.h*(obj.h+1)//2, "height length")
    if brute:
        crosscheck(obj, records)
    return records, obj.cuts

def crosscheck(obj, records):
    # Independent full enumeration. Recover V by two discrete integrations.
    k, h = obj.k, obj.h
    direct = {}
    for choices in product([-1, 1], repeat=h):
        sig = signs(k, [0, *choices])
        u = obj.field(sig)
        height = [0]
        for val in sig[:-1]:
            height.append(height[-1]+k*val-1)
        offset, rem = divmod(sum(height), k)
        require(not rem, "integer normalization")
        v = [0]
        for val in height[1:]:
            v.append(v[-1]+val-offset)
        require(all(v[i-1]+v[(i+1)%k]-2*v[i] == k*sig[i]-1 for i in range(k)),
                "direct double primitive")
        # E times k^2*UNIT; tilt contribution is -2*lambda*k*UNIT*sum(v).
        direct[as_word(sig)] = (sum(a*b for a, b in zip(v, u)), sum(v))
    for i, (word, _, left, right, *_) in enumerate(records):
        if right is None:
            continue
        mid = (right.hi+right.lo)*k*UNIT
        x, y = mid.numerator, mid.denominator
        score = {s: a*y-x*b for s, (a, b) in direct.items()}
        expected = {word, records[i+1][0]}
        minimum = min(score.values())
        require({s for s in score if score[s] == minimum} == expected,
                ("full envelope mismatch", k, i))


def previous(k):
    # Compare with the independently certified champions, never used in walk().
    from verify_ring_next_search import candidate
    if k <= 11:
        return "0"+"01"*(k//2)
    if k <= 65:
        return candidate(k, "P"+str((k+1)//14))
    return candidate(k, "S"+str(3 if k < 75 else 4 if k < 87 else 5))


def show_bound(bound, default):
    return show(bound, 9) if bound else default

def report(k):
    records, count = walk(k, brute=k <= 39)
    best = max(records, key=lambda r: r[1].lo)
    word, gain, left, right, bits, _ = best
    require(all(row is best or gain.lo > row[1].hi for row in records),
            ("multiple best path words", k))
    zero, = (r for r in records if (not r[2] or r[2].hi < 0)
             and (not r[3] or r[3].lo > 0))
    # The local test uses only end changes and adjacent pair swaps.
    obj = Path(k)
    obj.bits = bits
    u = obj.field(signs(k, bits))
    short = min(m for m, i, j, s in Mirror.proposals(obj, bits, u) if i == j)
    require(abs(short) > obj.margin, "uncertain local test")
    if k <= 87:
        require(canonical(word) == canonical(previous(k)), ("missed leader", k))
        require((zero is best) == (k in (5, 7, 9, 13, 15, 17)), "unbiased")
        require((short > 0) == (zero is best or k == 27), "local stability")
        require(left is None or right.lo-left.hi > Q(33, 1000), "narrow interval")
    print(f"k={k} states={len(records)} cuts={count} F={defects(word)} "
          f"zero={zero is best} local={short>0} "
          f"left={show_bound(left, '-inf')} right={show_bound(right, '+inf')}")
    return len(records), count


def missed_layer(k):
    """A strict witness against the entire tilted path (not an optimizer claim)."""
    require(k in (115, 117), "use 115 or 117")
    obj = Path(k)
    records, _ = walk(k)
    target = [0]+[-1]*(obj.h-9)+[2*int(c)-1 for c in "100101010"]
    word = signs(k, target)
    field = obj.field(word)
    candidate = obj.log_gain(field)
    best = max(records, key=lambda row: row[1].hi)
    gap = candidate-best[1]
    require(gap.lo > Q(1, 100*k*k), "strictly beats every path state")
    require(len(records) == (91 if k == 115 else 95), "path size")
    require(best[4] == [0]+[-1]*(obj.h-8)+[2*int(c)-1 for c in "10010101"],
            "unexpected best word")
    require(all(row is best or row[1].hi < best[1].lo for row in records),
            "ambiguous best word")
    i = obj.h-3  # the first of the two skipped cells
    selected = [i, i+2]
    whole = [i-6, i-3, i, i+2]
    row = next(row for row in records if row[5] == whole)
    require(row[3].lo > -1 and row[3].hi < 0, "crossing")
    data = row[4].copy()
    for j in selected:
        data[j] += 2
        data[j+1] -= 2
    require(data == target, "partial jump")
    lam = Q(-11, 25) if k == 115 else Q(-9, 20)
    for value, p, q, side in Mirror.proposals(obj, target, field):
        mass = 4*(q-p+1)+(2*obj.b-1-k if not p else 0)-(2 if q == obj.h else 0)
        require(value+lam*(k*UNIT*side*mass) > obj.margin, "not stable")
    print(f"k={k}: all {len(records)} path states lose; gap to best",
          show(gap, 14), "in log gain; stable off-path at", lam)


def display_data():
    """The plot shows approximations; do not use it to certify a tie."""
    import json
    data = {}
    for k in (11, 27, 67, 75, 87, 115, 117):
        rows, _ = walk(k)
        record = {"states": []}
        for word, gain, left, right, bits, layer in rows:
            record["states"].append([
                "".join(str((s+1)//2) for s in bits[1:]),
                round(float(gain.lo), 10),
                round(float(right.lo), 10) if right else None,
            ])
        if k in (115, 117):
            bits = "100101010".zfill(k//4)
            obj = Path(k)
            g = obj.log_gain(obj.field(signs(k, [0]+[2*int(x)-1 for x in bits])))
            record["other"] = [bits, round(float(g.lo), 10)]
        data[k] = record
    print(json.dumps(data, separators=(",", ":")))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, help="one odd k >=5; above 87, path only")
    parser.add_argument("--json", action="store_true", help="emit demo data")
    args = parser.parse_args()
    if args.json:
        display_data()
        return
    if args.size is not None:
        if args.size < 5 or not args.size % 2:
            parser.error("use odd k >= 5")
        report(args.size)
        if args.size > 87:
            print("Path winner only, not a certificate for all words.")
        return
    totals = list(zip(*(report(k) for k in range(5, 88, 2))))
    print("PASS: 42 path winners match the previous global table. "
          f"{sum(totals[0])} states, {sum(totals[1])} min-cuts.")
    print("Complete mirror-word enumeration through 39 checked all surrogate breakpoints.")
    for k in (115, 117):
        missed_layer(k)


if __name__ == "__main__":
    main()
