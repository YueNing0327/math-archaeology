"""Exact tests for the two-coordinate restrictions in ring-slope-family.md.

Compute on individual words by contiguous cuts, not by evaluating Ihara
polynomials. The only nontrivial small table used is the weight-12 D_4.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb

from verify_ring_edge_depth_finite import delta


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def first_layer(word):
    # Positive single-zeta convention, exactly one 1.
    require(word.count("1") == 1 and len(word) % 2 == 1, word)
    i = word.index("1")
    return (-1)**i * comb(len(word)-1, i)


def compose(word, length, inner_depth, inner, outer):
    # The right-hand operator acts first. On the first possible layer
    # the inner block must consume precisely its minimum number of 1s.
    marked = "0"+word+"1"
    value = 0
    for i in range(len(word)-length+1):
        j = i+length
        sign = int(marked[j+1])-int(marked[i])
        if sign and word.count("1", i, j) == inner_depth:
            v = inner(word[i:j])
            if v:
                value += sign*v*outer(word[:i]+word[j:])
    return value


def check():
    data = delta()
    def base(word):
        return Q(data[int(word, 2)], 288)

    @cache
    def read(word, h):
        d, n = word.count("1"), len(word)
        if not h and d == 4:
            return base(word)
        if h and d == 2:
            require(n == 2*h+4, ("weight", word, h))
            return (compose(word, 3, 1, first_layer, first_layer)
                    - compose(word, n-3, 1, first_layer, first_layer))
        def previous(shorter):
            return read(shorter, h)
        return (compose(word, 3, 1, first_layer, previous)
                - compose(word, n-3, d-1, previous, first_layer))

    # Directly check the single-nonzero-coordinate base case.
    for i in range(5):
        require(not base("1"*i+"0"*8+"1"*(4-i)), ("singleton", i))
    checks = 0
    for d in range(4, 21):
        for k in range(2*d+1):
            word = "1"*(d-1)+"0"*k+"1"+"0"*(2*d-k)
            j = k//2
            expected = Q(691, 144)*(-1)**j*comb(d-1, j) if k % 2 else 0
            require(read(word, 0) == expected, ("diagonal", d, k))
            checks += 1
    for d in range(2, 21):
        for h in range(2, 13):
            a = d+h-1
            word = "1"*(d-1)+"01"+"0"*(2*a-1)
            require(read(word, h) == 2-2*h, ("higher weights", d, a))
            checks += 1
    print("PASS:", checks, "direct word readings; depth through 20")


if __name__ == "__main__":
    check()
