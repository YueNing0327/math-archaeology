"""Read an explicit Lyndon family by contiguous cuts of binary words.
See ring-gap-trade-ray.md. Standard library, integer arithmetic.
"""
from functools import cache
from math import comb, gcd

from verify_ring_edge_depth_finite import delta
from verify_ring_gap_marks import mobius
from verify_ring_gap_five import compositions
from verify_ring_slope_family import compose, first_layer, require


def leading(word):
    # Largest cyclic rotation in the usual integer order.
    return all(word > word[i:]+word[:i] for i in range(1, len(word)))


def tree(word):
    if len(word) == 1:
        out = "E"
        for _ in range(word[0]):
            out = ("X", out)
        return out
    j = next(i for i in range(1, len(word)) if leading(word[i:]))
    return tree(word[:j]), tree(word[j:])


def indices(word):
    sequence = [1]*(2+word[0])+[2]
    for i in word[1:]:
        sequence.extend([1]*(3+i)+[2])
    return (2*len(sequence)+3-len(word), *reversed(sequence))


def binary(indices_descending):
    return "".join("1"+"0"*(n-1) for n in reversed(indices_descending))


@cache
def depth(node):
    if isinstance(node, str):
        return 4 if node == "E" else 1
    return depth(node[0])+depth(node[1])


def reader():
    # The polynomial bracket corresponds to the opposite order of cut composition.
    data = delta()

    @cache
    def read(node, word):
        if node == "E":
            c = -data[int(word, 2)]
            require(c % 2 == 0, "normalization")
            return c//2
        if node == "X":
            return first_layer(word)
        def act(first, second):
            d = depth(first)
            return compose(word, 3*d, d, lambda part: read(first, part),
                           lambda rest: read(second, rest))
        a, b = node
        return act(a, b)-act(b, a)
    return read


def count(d, t):
    n = d-3*t
    return sum(mobius(j)*comb(n//j, t//j)
               for j in range(1, gcd(n, t)+1) if n % j == t % j == 0)//n


def predict(d):
    return sum(count(d, t) for t in range(1, d//4+1))


def main():
    read = reader()
    tests = 0
    ranks = []
    for d in range(4, 21):
        keys = [a for t in range(1, d//4+1)
                for a in sorted(compositions(d-4*t, t), reverse=True) if leading(a)]
        require(len(keys) == predict(d), ("dimension", d))
        ranks.append(len(keys))
        for row in keys:
            term = tree(row)
            require(depth(term) == d, row)
            for col in keys:
                ix = indices(col)
                bits = binary(ix)
                require(len(ix) == d and ix[0] >= 2 and sum(ix) == 3*d, ix)
                value = read(term, bits)
                if len(col) < len(row) or (len(col) == len(row) and col > row):
                    require(not value, ("triangle", row, col, value))
                elif row == col:
                    require(value == (-691)**len(row), ("diagonal", row, value))
                tests += 1
        read.cache_clear()
    require(ranks[:13] == [1, 1, 1, 1, 1, 2, 2, 3, 3, 5, 6, 8, 10], "finite overlap")
    print("PASS: depths 4..20, direct cut entries", tests, "ranks", ranks)
    # Independent count by weighted words in X (length 1), E (length 4).
    # Logarithmic derivative of 1/(1-x-x^4) gives the recurrence.
    trace = [4, 1, 1, 1]
    for n in range(4, 101):
        trace.append(trace[-1]+trace[-4])
        require(sum(j*predict(j) if j > 1 else 1 for j in range(1, n+1)
                    if n % j == 0) == trace[n], ("Witt", n))
    print("PASS: dimension at 25, 50, 100", [predict(n) for n in (25, 50, 100)])


if __name__ == "__main__":
    main()
