"""Evaluate the ordinary (non-cyclic) linearized Ihara action independently
of the sparse-point and common-last-gap formulas in ring-gap-tree.md.
"""
from functools import lru_cache
from itertools import product
from math import comb
from random import Random


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def field_test(p):
    # Polynomial x^3-a*x-b is irreducible iff it has no linear factor.
    a, b = next((a, b) for a in range(p) for b in range(1, p)
                if all((x**3-a*x-b) % p for x in range(p)))
    zero, one = (0, 0, 0), (1, 0, 0)
    def add(x, y):
        return tuple((s+t) % p for s, t in zip(x, y))
    def scale(c, x):
        return tuple(c*s % p for s in x)
    def sub(x, y):
        return add(x, scale(-1, y))
    @lru_cache(maxsize=50000)
    def mul(x, y):
        d, e, f = x
        r, s, t = y
        g, h = e*t+f*s, f*t
        return ((d*r+b*g) % p, (d*s+e*r+a*g+b*h) % p, (d*t+e*s+f*r+a*h) % p)
    @lru_cache(None)
    def power(x, n):
        if n == 0:
            return one
        z = power(x, n//2)
        t = mul(z, z)
        return mul(x, t) if n % 2 else t
    @lru_cache(None)
    def depth(tree):
        return 1 if isinstance(tree, int) else depth(tree[0])+depth(tree[1])

    @lru_cache(None)
    def evaluate(tree, y):
        require(len(y) == depth(tree)+1, "arity")
        if isinstance(tree, int):
            return power(sub(y[1], y[0]), tree-1)
        f, g = tree
        def action(f, g):
            r, s = depth(f), depth(g)
            total = mul(evaluate(f, y[:r+1]), evaluate(g, y[:1]+y[r+1:]))
            for i in range(1, s+1):
                left = evaluate(f, y[i:i+r+1])
                right = sub(evaluate(g, y[:i+1]+y[i+r+1:]), evaluate(g, y[:i]+y[i+r:]))
                total = add(total, mul(left, right))
            return total
        return sub(action(f, g), action(g, f))

    def leaf(data):
        i, j, s = data
        ell = p**s
        out = (3, ell)
        for entry in [ell]*j+[3]*i:
            out = (entry, out)
        return out

    def words(tree):
        if len(tree) == 3:
            return [((tree,), 1)]
        out = []
        for i, c in words(tree[0]):
            for j, d in words(tree[1]):
                out += [(i+j, c*d), (j+i, -c*d)]
        return out

    def substitute(tree):
        if len(tree) == 3:
            return leaf(tree)
        return substitute(tree[0]), substitute(tree[1])

    def split(n, size):
        if size == 1:
            yield (n,)
        else:
            for j in range(n+1):
                for tail in split(n-j, size-1):
                    yield (j,)+tail

    def measured(plain, x, tags):
        t = len(x)-1
        result = zero
        for gaps in split(depth(plain)-t, t+1):
            weight = one
            for var, order in zip(tags, gaps):
                weight = mul(weight, power(var, order))
            for signs in product((1, -1), repeat=t+1):
                coords = tuple(z for c, v, k in zip(signs, x, gaps)
                               for z in ((scale(c, v),)+(zero,)*k))
                result = add(result, scale(signs[0]*signs[-1], mul(weight, evaluate(plain, coords))))
        return scale(pow(2**(t+1), -1, p), result)

    def predicted(tree, x, tags):
        result = zero
        for word, c in words(tree):
            value = scale(c*(-1)**(len(word)-1), one)
            for n, (i, j, s) in enumerate(word):
                m = (p**s-1)//2
                u, v = power(x[n], 2), power(x[n+1], 2)
                base = scale(-3, mul(mul(x[n], x[n+1]), sub(power(u, m), power(v, m))))
                value = mul(value, base)
                value = mul(value, power(sub(v, u), i))
                value = mul(value, power(sub(power(v, m), power(u, m)), j))
                value = mul(value, power(sub(tags[-1], tags[n]), 1+i+j))
            result = add(result, value)
        return result

    rng = Random(60798+p)
    def sample():
        return tuple(rng.randrange(p) for _ in range(3))

    A, B, C, D, F = (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2)
    for tree in (A, B, C, D, (A, B), (B, C), (A, D), (A, (B, A)),
                 ((B, C), A), (A, (B, C)), (A, F), (B, F)):
        plain = substitute(tree)
        t = len(words(tree)[0][0])
        for _ in range(100):
            x = tuple(sample() for _ in range(t+1))
            tags = tuple(sample() for _ in range(t+1))
            rhs = predicted(tree, x, tags)
            if rhs != zero:
                break
        require(rhs != zero, ("extension", tree))
        require(measured(plain, x, tags) == rhs, ("gap formula", p, tree))
        for gaps in split(depth(plain)-t+1, t):
            coords = tuple(z for v, k in zip(x, gaps) for z in ((v,)+(zero,)*k))
            require(evaluate(plain, coords) == zero, ("support", tree, gaps))
        evaluate.cache_clear()
    print("PASS: 12 nonzero path and smaller-support tests over F_%d^3." % p)


def separation():
    for k in range(3, 42):
        table = []
        for x, y in ((1, 3), (1, 4)):
            L, V, U = (x-y)**2, y*y, x*x
            def f(m):
                return L*(U**m-V**m)+V*(L**m-U**m)+U*(V**m-L**m)
            require(f(3) == f(2)*(L+U+V), "two-site identity")
            table.append([(V-U)**(k-2)*c for c in (f(2)*(U+V), f(3))])
        (a, b), (c, d) = table
        require(a*d != b*c, "two-site separation")
    print("PASS: mixed weight 5 and 7 comparison for lengths 3 through 41.")


if __name__ == "__main__":
    for p in (5, 7, 11):
        field_test(p)
    separation()
