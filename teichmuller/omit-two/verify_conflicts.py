"""Exact finite checks for conflicts.md. Python 3.11+, standard library only.
No LP solver is used. Vertices 0,...,m-1 and A=m,B=m+1; indices modulo m.
"""
from collections import Counter
from itertools import product


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def arcs(c):
    return zip(c, c[1:] + c[:1])


def table(parts):
    out = Counter()
    for cycle, count in parts.items():
        check(count >= 0 and 2 <= len(cycle) == len(set(cycle)), (cycle, count))
        if count:
            for edge in arcs(cycle):
                out[edge] += count
    return out


def scaled(parts, n):
    return Counter({k: v*n for k, v in parts.items()})


def five():
    # The table of section 6 multiplied by four.
    target = Counter()
    a = 0
    for x in (1, 2):
        target[a, x] = 8
        target[x, 3-x] = 3
    for y in (3, 4):
        target[y, a] = 8
        target[y, 7-y] = 3
    for x, y in product((1, 2), (3, 4)):
        target[x, y] = 4
    for x, y in product((1, 2), (3, 4)):
        X, Y = 3-x, 7-y
        parts = Counter({(a, x, y): 4})
        for i, j, f in ((x, Y, 3), (X, y, 1), (X, Y, 2)):
            parts[a, 3-i, i, j] = f
            parts[a, i, j, 7-j] = 4-f
        check(table(parts) == target, ("five", x, y))
        check(sum(v for c, v in parts.items() if len(c) == 3) == 4, "five price")


class Family:
    def __init__(self, r):
        check(r >= 2 and r % 3, r)
        self.r = r
        self.m = m = 2*r
        self.ell = ell = r % 3
        self.t = t = (ell*r - 1)//3
        self.H = H = tuple(range(m))
        self.Z = Z = (m, m+1)
        self.T = T = tuple(m + int(i % 2 == 0) for i in H)
        self.K = [(i, T[i]) + self.segment(i+2, i) for i in H]
        self.P = [(i, T[i]) + self.segment(i+4, i) for i in H]
        self.D = [(i, T[i], T[(i+1) % m]) + self.segment(i+1, i) for i in H]
        self.E = [(i, T[i]) + self.segment(i+6, i) for i in H] if m >= 8 else []
        self.q = q = table(Counter({H: m-4+ell, Z: t, **{(i, T[i]): 1 for i in H}}))
        self.pad = Counter()
        for i in H:
            for j in H:
                if j != i and (j-i) % m != 1:
                    self.pad[self.segment(j, i) + (i,)] += 1
            for u in Z:
                self.pad[(i, u) + self.segment(i+1, i)] += 1
        self.plus = q + table(self.pad)
        check(len(self.plus) == (m+2)*(m+1), ("strict", r))
        self.y = y = [[0]*(m+2) for _ in range(m+2)]
        for i in H:
            for j in H:
                y[i][j] = 1 if (j-i) % m == 1 else -((i-j) % m)
            for u in Z:
                y[i][u] = y[u][i] = 2-r - 3*int(u != T[i])
        y[m][m+1] = y[m+1][m] = -3
        check(sum(v*y[i][j] for (i, j), v in self.plus.items()) == 2, ("score", r))
        for c in list(self.pad) + self.P + self.D:
            check(len(c) != m and sum(y[i][j] for i,j in arcs(c)) == 0, ("pad", c))
        check(len({frozenset(c) for c in self.K+[H]}) == m+1, ("distinct", r))
        self.verify(scaled(Counter(self.P), r-t) + scaled(Counter(self.D), t)
                    + Counter([H]), r, H)

    def segment(self, start, end):
        """H path, including start but excluding end."""
        return tuple((start+i) % self.m for i in range((end-start) % self.m))

    def verify(self, parts, n, paid):
        check(table(parts) == scaled(self.q, n), ("edges", self.r, n, paid))
        check([(c,v) for c,v in parts.items() if len(c) == self.m and v] ==
              [(paid, 1)], ("price", self.r, n, paid))

    def leaf(self, i):
        parts = Counter(self.P)
        parts[self.K[i]] += 1
        parts[self.P[i-2]] -= 1
        for h in range(self.t):
            j = (i+6*h) % self.m
            for k in (j, (j+3) % self.m):
                parts[self.P[k]] -= 1
                parts[self.D[(k+3) % self.m]] += 1
        self.verify(parts, 1, self.K[i])

    def remainder(self, s):
        m = self.m
        if m == 4:
            A, B = self.Z
            parts = Counter([self.H, (0,B,1,A,3), (0,B,A,1,2,3),
                             (2,B), (0,1,2,3,A,B)])
            pad = self.pad.copy()
            pad[(0,B,1,2,3)] -= 1
            check(min(pad.values()) >= 0 and table(parts + pad) == self.plus,
                  "six point adjustment")
            return
        b, rho = divmod(s*self.ell-1, 3)
        delta = (self.r-s) % 3
        L = (rho*m+2*delta)//3
        high = {3*i % m for i in range(1, L+1)}
        extra = set(range(0, 2*delta, 2))
        parts = Counter({self.H: 1, self.Z: s*self.t - b*self.r - L//2})
        for i in self.H:
            d, f = b+int(i in high), int(i in extra)
            parts[self.D[i]] = d
            parts[self.E[i]] = f
            parts[self.P[i]] = s-d-f
        self.verify(parts, s, self.H)

    def all_scores(self):
        """Enumerate all simple cycles exactly once, keeping the smallest point first."""
        n, y = self.m+2, self.y
        positive = {}
        num = 0

        def visit(start, last, unused, weight, route):
            nonlocal num
            if last != start:
                num += 1
                score = weight + y[last][start]
                if score > 0:
                    positive[route] = score
            unused_all = unused
            while unused:
                bit = unused & -unused
                nxt = bit.bit_length()-1
                visit(start, nxt, unused_all ^ bit, weight+y[last][nxt], route+(nxt,))
                unused ^= bit

        for i in range(n-1):
            visit(i, i, (1 << n) - (1 << (i+1)), 0, (i,))

        def rotate(c):
            p = c.index(min(c))
            return c[p:] + c[:p]

        expected = {rotate(c): 2 for c in self.K}
        expected[self.H] = self.m
        check(positive == expected, ("positive scores", n, positive))
        return num


if __name__ == "__main__":
    five()
    print("n=5: four unit choices after scaling by 4, exact edge check OK.")
    total = cuts = leaves = remainders = 0
    for r in range(2, 36):
        if r % 3 == 0:
            continue
        f = Family(r)
        for i in f.H:
            f.leaf(i)
            leaves += 1
        for s in range(1, r):
            f.remainder(s)
            remainders += 1
        if r <= 4:
            count = f.all_scores()
            total += count
            print(f"n={2*r+2}: {count} simple cycles, only H and its {2*r} replacements positive.")
        cuts += 1
    print(f"PASS: {cuts} families through n=72; {leaves} leaf rewrites, "
          f"{remainders} indivisible remainders, {total} cycle scores.")
