"""Check the fixed finite inputs for ring-edge-three.md. Uses exact rationals."""
from fractions import Fraction
from math import comb

from verify_ring_gap_five import nest
from verify_ring_gap_five_lift import determinant, require
from verify_ring_gap_six_lift import depth, symbols, evaluator, interpolate, CORES


NAMES = ("D", "M", "N", "G", "HE", "YF", "YZE", "YYYE")
WORDS = {name: next(iter(CORES[name])) if name in CORES else name for name in NAMES}


def on_edge(ev, word):
    node = nest(word)
    r = depth(node)
    values = []
    # Degree at most 2r+6. Verify every placement of the zero sites.
    for v in range(2, 2*r+9):
        base = ev(node, (1, v)+(0,)*(r-1))
        values.append(Fraction(base, v*(1-v*v)*(v*v-1)**(r-2)))
        for j in range(1, r):
            val = ev(node, (1,)+(0,)*j+(v,)+(0,)*(r-1-j))
            require(val == (-1)**j*comb(r-1, j)*base, ("edge", word, v, j))
    def basis(v):
        return [(1+v*v)**(3-i)*v**i for i in range(4)]
    matrix = [basis(v) for v in range(2, 6)]
    denom = determinant(matrix)
    require(denom, "interpolation")
    coeffs = [determinant([row[:i]+[entry]+row[i+1:]
                           for row, entry in zip(matrix, values[:4])])/denom
              for i in range(4)]
    require(all(sum(a*b for a, b in zip(coeffs, basis(v))) == val
                for v, val in enumerate(values, 2)), ("shape", word))
    ev.cache_clear()
    return values[:4]


def missing(ev, word):
    node = nest("X"*(7-depth(nest(word)))+word)
    require(depth(node) == 7, word)
    # Weight 27, depth 7 gives polynomial degree 20.
    result = interpolate([ev(node, (a, 2*a)+(0,)*5+(1,)) for a in range(21)])
    ev.cache_clear()
    return result[3:7]


def check_blind(ev):
    matrix = [on_edge(ev, WORDS[c])+missing(ev, WORDS[c]) for c in NAMES]
    visible = determinant([r[:4] for r in matrix[:4]])
    full = determinant(matrix)
    require(visible == 38814504220800 and full == 8754444050303661566455505668608000,
            ("determinants", visible, full))
    print("PASS: four edge columns and four missing-gap columns", visible, full)
    rows = []
    for name in ("V", "W"):
        terms = CORES[name]
        r = depth(nest(next(iter(terms))))
        values = [sum(coef*ev(nest(w), (a, 2*a)+(0,)*(r-2)+(1,))
                      for w, coef in terms.items()) for a in range(2*r+5)]
        f = interpolate(values)
        require(not any(f[:3]), ("early jet", name))
        rows.append([(-1)**r*f[i] for i in (3, 4)])
        ev.cache_clear()
    require(abs(determinant(rows)) == 1029062207204913024, rows)
    print("PASS: cost-two normalized blind columns", determinant(rows))


def count(d):
    a = [1]
    for n in range(1, d+1):
        a.append(a[-1]+(a[n-4] if n >= 4 else 0))

    def power(n, k):
        if n < 0:
            return 0
        if k == 1:
            return a[n]
        return sum(a[i]*power(n-i, k-1) for i in range(n+1))

    triples = power(d-3, 3)-(a[d//3-1] if d % 3 == 0 else 0)
    require(triples % 3 == 0, "period correction")
    return (power(d-1, 1)+power(d-4, 1)-power(d-2, 1)
            +power(d-2, 2)+power(d-5, 2)+triples//3)


if __name__ == "__main__":
    check_blind(evaluator(symbols()))
    print("dimensions for 1 <= d <= 17:", [count(d) for d in range(1, 18)])
