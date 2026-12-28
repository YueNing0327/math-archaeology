"""Small exact checks for ring-edge-all-depth.md (standard library).

The bracket tests sum over zero placements using the original non-cyclic
action.  They do not use star reduction or the tree insertion rule.
"""
from math import prod

from verify_ring_gap_five import compositions, nest
from verify_ring_gap_five_lift import determinant, generators, relation
from verify_ring_gap_six_lift import (
    CORES, SHAPES, core_depth, depth, edges, evaluator, interpolate, require,
)


def visible():
    for names, lo, hi, expected in (("AU", 1, 3, -3455), ("BCF", 2, 5, -86808)):
        value = determinant([SHAPES[name][lo:hi] for name in names])
        require(value == expected, ("visible", names, value))
        print("Visible minor", names, value)


def translate(n, term):
    for _ in range(n):
        term = ("X", term)
    return term


def tail_check(evaluate, name, n, tail):
    # tail is in the order of the final slots, innermost E first.
    t = 2+len(tail)
    r = core_depth(name)
    terms = []
    for word, coefficient in CORES[name].items():
        term = translate(n, nest(word))
        for a in tail:
            term = (translate(a, "E"), term)
        terms.append((term, coefficient))
    d = r+n+sum(4+a for a in tail)
    require(all(depth(term) == d for term, _ in terms), "depth")
    # h_0=0, T_0=T_t=0.  Fix h_i rather than z_i: z_i=-h_i+O(x^2),
    # so the two leading orders are unchanged.
    h = (0, 2, -3, 5)[:t]
    placements = []
    for gaps in compositions(d-t, t-1):
        slope = [1]
        factor = 1
        for i, gap in enumerate(gaps, 1):
            slope.extend([i+1]+[0]*gap)
            factor *= sum(h[:i+1])**gap
        placements.append((slope, factor))
    values = []
    for x in range(2*d+5):  # polynomial degree <= weight-depth = 2d+4
        total = 0
        for slope, factor in placements:
            y = tuple(i*x for i in slope)+(1,)
            total += factor*sum(c*evaluate(term, y) for term, c in terms)
        values.append(total)
        evaluate.cache_clear()
    jet = interpolate(values)
    row = {"V": (-719811936, 3609057068), "W": (2879247744, -13006601788)}[name]
    scale = h[1]**(r-2)*(-h[1])**n
    scale *= prod(691*(i+1)*(-h[i])**(a+3) for i, a in enumerate(tail, 2))
    require(jet[:t+3] == [0]*(t+1)+[scale*c for c in row],
            ("tail insertion", name, n, tail, jet[:t+3]))
    return [jet[t+1]/scale, jet[t+2]/scale]


def main():
    table = generators()
    evaluate = evaluator({
        "E": relation(table, [(3, 9, 1), (5, 7, -3)], 144),
        "F": relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288),
    })
    edges(evaluate)
    visible()
    for n, tail in ((0, ()), (2, (1,)), (1, (0, 1)), (1, (1, 0))):
        rows = [tail_check(evaluate, name, n, tail) for name in "VW"]
        value = determinant(rows)
        require(value == -1029062207204913024, ("blind", value))
        print("Blind minor, outer X count and E slots:", value, n, tail)
    print("PASS: shapes, minors, zero-gap insertion signs and order.")


if __name__ == "__main__":
    main()
