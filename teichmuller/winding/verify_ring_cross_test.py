"""Exact constants and a free-word test before any MZV reductions."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def interval_check():
    p = (Q("5.0749425176690577"), Q("5.0749425176690578"))
    A = (Q("7.52312042502"), Q("7.52312042503"))
    lo, hi = 1/p[1], 1/p[0]
    require(Q("0.1970465668366") < lo < hi < Q("0.1970465668367"), "reciprocal")
    left, right = A[0]*lo**2, A[1]*hi**2
    require(Q("0.29210282608") < left < right < Q("0.29210282610"), "window")
    require(Q(39, 100) < 2*lo < 2*hi < (1-hi)/2, "depth")
    require(1-5*lo < Q(148, 10000) and 6*lo-1 > Q(182, 1000), "slack")
    print("PASS: reciprocal, window, depth and slack rational intervals.")


def pair_free_words():
    # Each segment reports only (weight, length, last index). The
    # interpretation below does not look at a segment's interior.
    @cache
    def segment(weight, length, last, final):
        if last == 1:
            return {}
        left = () if length == 1 else (weight-last-length+2,)+(1,)*(length-2)
        out = Counter({left+(last,): 1})
        if not final:
            out[(weight-length+1,)+(1,)*(length-1)] -= 1
        return {w: c for w, c in out.items() if c}

    @cache
    def expand(word):
        terms = Counter()
        for i in range(1, len(word)+1):
            a, b = word[:i], word[i:]
            block = segment(sum(a), i, a[-1], not b)
            if not block:
                continue
            if b:
                require(i >= 2 and a[-1] >= 2, "internal area")
            pairs = expand(b) if b else {((), 0): 1}
            for u, c in block.items():
                for (v, size), e in pairs.items():
                    terms[u+v, size+1] += c*e
        return {k: v for k, v in terms.items() if v}

    tested = 0
    for depth in range(1, 8):
        for word in product((1, 2, 3), repeat=depth):
            if word[-1] == 1:
                continue
            out = Counter()
            for (target, cuts), coeff in expand(word).items():
                require(cuts <= (depth+1)//2 and target[-1] >= 2, "depth ceiling")
                out[target] += coeff
            require({k: v for k, v in out.items() if v} == {word: 1}, word)
            tested += 1
    print(f"PASS: {tested} words over 1,2,3 with internal 1s allowed.")


def low_weights():
    from verify_ring_bridge_poles import bracket
    from verify_ring_edge_depth_finite import bits, lifted
    E, F, G, H = map(lifted, (3, 5, 7, 9))
    A = bracket(E, F, 3, 5)
    probes = {8: (A,), 10: (bracket(E, G, 3, 7),),
              11: (bracket(E, A, 3, 8),),
              12: (bracket(E, H, 3, 9), bracket(F, G, 5, 7))}
    expected = {(8, 1): (36,), (10, 1): (64,), (11, 2): (-72,),
                (12, 1): (1728, 576), (12, 3): (-14728, -1224)}
    for (weight, copies), value in expected.items():
        end = weight-2*copies
        index = bits((1, 0)*copies+(1,)+(0,)*(end-1))
        reading = tuple(row[index] for row in probes[weight])
        require(reading == value, (weight, copies, reading))
    a, b = expected[12, 1]
    c, d = expected[12, 3]
    require(a*d-b*c == 6368256, "weight 12 determinant")
    print("PASS: one-endpoint indecomposable probes through 12.")
    for w in range(7, 137):
        require(((w-2)//5)*Q("5.0749425176690578") < w, ("comparison", w))
    require(27*Q("5.0749425176690577") > 137, "first inconclusive comparison")
    print("PASS: strict upper-bound comparison for weights 7 to 136.")


if __name__ == "__main__":
    low_weights()
    interval_check()
    pair_free_words()
