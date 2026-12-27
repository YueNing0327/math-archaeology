"""Exact finite checks of transport-box.md. Only the standard library is used."""
from itertools import product
from math import lcm, prod


def anchored(gate, lengths):
    """Integral of max(gate, x_1,...,x_d) on the anchored box, times C_d."""
    scale = lcm(*range(1, len(lengths) + 2))
    top = max(gate, *lengths)
    total = scale * top * prod(lengths)
    # Integral of the volume below height t, split at every side length.
    left = gate
    for right in sorted(set(lengths)):
        if right <= gate:
            continue
        coef = prod(t for t in lengths if t <= left)
        degree = 1 + sum(t > left for t in lengths)
        total -= (scale // degree) * coef * (right ** degree - left ** degree)
        left = right
    return total


def rect_cost(gate, lo, hi):
    """Integer monomial integration with inclusion-exclusion at translated corners."""
    d = len(lo)
    return sum((-1) ** sum(bits) *
               anchored(gate, tuple(lo[i] if b else hi[i] for i,b in enumerate(bits)))
               for bits in product((0,1), repeat=d))


def all_shapes(grid, weights, gate):
    """All nonempty unions. Grid endpoints are integers, not uniform labels."""
    axes = range(len(grid))
    cells = []
    for idx in product(*(range(len(g)-1) for g in grid)):
        lo = tuple(grid[i][idx[i]] for i in axes)
        hi = tuple(grid[i][idx[i]+1] for i in axes)
        widths = tuple(hi[i]-lo[i] for i in axes)
        vol = prod(widths)
        line = tuple((i, idx[:i]+idx[i+1:]) for i in axes)
        v = rect_cost(gate, tuple(lo[i]*weights[i] for i in axes),
                      tuple(hi[i]*weights[i] for i in axes))
        cells.append((lo,hi,widths,vol,line,v))
    ties = 0
    for mask in range(1,1 << len(cells)):
        chosen = [cell for i,cell in enumerate(cells) if mask & (1<<i)]
        lengths = {}
        volume = cost = 0
        for _,_,w,v,key,c in chosen:
            volume += v
            cost += c
            for i in axes:
                lengths[key[i]] = lengths.get(key[i],0)+w[i]
        b = tuple(sum(v*(lo[i]+hi[i]+lengths[key[i]]) for lo,hi,_,v,key,_ in chosen)
                  for i in axes)   # 2 * B_i
        scaled = tuple(b[i]*weights[i] for i in axes)
        # cost = C_d * product(weights) * integral on E.
        left = 2*cost*prod(scaled)
        right = prod(weights)*anchored(2*volume*gate,scaled)
        if left < right:
            raise ArithmeticError((grid, weights, gate, mask, left, right))
        ties += int(left == right)
    # Every initial box must achieve equality.
    if ties < prod(len(g)-1 for g in grid):
        raise ArithmeticError("not enough box equalities")
    return (1<<len(cells))-1, ties


def check_power_root():
    # log 2 = 2*atanh(1/3), retain terms of degrees 1 and 3.
    from fractions import Fraction as Q
    log_two_lower = 2*(Q(1,3) + Q(1,81))
    if log_two_lower <= Q(".073")*Q("9.411"):
        raise ArithmeticError("exponential chord")
    k = Q(1,6) + 2*Q(".073")/(3*Q("10.411"))
    if 2*k*Q("2.92") <= 1:
        raise ArithmeticError("root coefficient")
    print("power correction: kappa >",k,"and 1/(2*kappa) < 2.92")


def check_binary():
    # Independently integrate (6) after multiplying by 6.
    examples = 0
    for a in range(1,12):
        for b in range(1,a+1):
            for c in range(14):
                if c <= b:
                    expected = 3*a*a*b + b**3 + 2*c**3
                elif c <= a:
                    expected = 3*a*a*b + 3*c*c*b
                else:
                    expected = 6*a*b*c
                if anchored(c, (a,b)) != expected:
                    raise ArithmeticError((a,b,c))
                examples += 1
    # Verify 6(X+Yz)/(3+z^2) <= X+sqrt(X^2+3Y^2) by cross multiplication.
    comparisons = 0
    for x in range(1,31):
        for y in range(x+1):
            for j in range(33):
                den = 3*32**2+j*j
                lhs = 6*(x*32**2 + y*j*32) - x*den
                if lhs > 0 and lhs**2 > den**2 * (x*x+3*y*y):
                    raise ArithmeticError((x,y,j))
                comparisons += 1
    return examples, comparisons


def main():
    check_power_root()
    shapes = ties = 0
    for grid,weights,gates in (
        (((0,1,3,7),(0,2,3,6,9)),(3,2),(0,3,11,19,29)),
        (((0,1,4),(0,2,3),(0,1,4,6)),(2,3,1),(0,1,3,6,9)),
    ):
        for gate in gates:
            n,e = all_shapes(grid,weights,gate)
            shapes += n
            ties += e
    print("max price: checked",shapes,"weighted grid unions;",ties,"equalities")
    print("binary formula cases and root comparisons:",*check_binary())
    print("PASS: finite tests only; see transport-box.md for the proof")


if __name__ == "__main__":
    main()
