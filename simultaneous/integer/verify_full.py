"""Integer edge-by-edge checks for the absorption in full-support.md.

Each exchange is generated as a list of explicitly directed simple cycles.
No solving library, floats, approximate matching or runtime input is used.
"""
from collections import Counter
from itertools import combinations


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def edges(c):
    return zip(c, c[1:] + c[:1])


def absorb(n, h, g):
    m, d = n-1, n-2
    k, ell = n-1, n
    common = tuple(range(1, d+1))
    H, K = common + (ell,), common + (k,)
    bound = n*(n-3)//2
    check(h >= g >= 0 and h+g <= bound, "bad multiplicities")
    pairs = set(combinations(range(1, n+1), 2))
    out = []

    def spend(a, b):
        pair = tuple(sorted((a,b)))
        check(pair in pairs, ("double spending", pair))
        pairs.remove(pair)

    def diagonal(c, a, b):
        spend(a, b)
        i, j = sorted((c.index(a), c.index(b)))
        check(2 <= j-i <= m-2, "not a diagonal")
        out.append(c[i:j+1])
        out.append(c[j:] + c[:i+1])

    def block(c, r):
        if not r:
            return
        check(1 <= r <= m-1 and r != m-2, "unsafe block length")
        selected = c[:r+1]
        for i, v in enumerate(selected):
            spend(k,v)
            j = c.index(selected[i-1])
            path = c[i:j+1] if j >= i else c[i:]+c[:j+1]
            out.append((k,) + path)

    if g:
        spend(k,ell)
        out.extend((H + (k,), K + (ell,)))

    if g <= m-2:
        for i in range(2, g+1):
            diagonal(K, k, i)
        remain = h - int(g > 0)
        opts = [(a,b) for a,b in combinations(H,2)
                if 2 <= H.index(b)-H.index(a) <= m-2]
        take = min(remain, len(opts))
        if remain-take == m-2:
            take -= 1
        for a,b in opts[:take]:
            diagonal(H,a,b)
        block(H[g:]+H[:g], remain-take)
    else:
        for i in range(2,d):
            diagonal(H,ell,i)
            diagonal(K,k,i)
        opts = [(a,b) for a,b in combinations(common,2) if b-a >= 2]
        for c in [H]*(h-m+2) + [K]*(g-m+2):
            diagonal(c,*opts.pop())

    out.extend(sorted(pairs))
    before = Counter((a,b) for a in range(1,n+1) for b in range(1,n+1) if a!=b)
    for c, count in ((H,h),(K,g)):
        for arc in edges(c):
            before[arc] += count
    after = Counter()
    for c in out:
        check(2 <= len(c) <= n and len(c) != m and len(c) == len(set(c)), c)
        after.update(edges(c))
    check(before == after, (n,h,g,before-after,after-before))
    return out


if __name__ == "__main__":
    total = 0
    for n in range(5, 17):
        bound = n*(n-3)//2
        count = 0
        for g in range(bound//2+1):
            for h in range(g, bound-g+1):
                absorb(n,h,g)
                count += 1
        total += count
        print(f"n={n}, capacity={bound}, cases={count}")
    print(f"PASS: {total} integer absorptions, all edge multiplicities checked.")
