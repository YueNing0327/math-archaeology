"""Independent integer checks for blocks.md.  Python 3.9+, standard library.

The two exact counterexamples use no numerically computed roots.  The grid
checks only test the layer accounting, not the continuous theorem.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("block verification failed")


def witness(dimension, exponent, width, ratio, thickness, power_upper, target):
    # a_j = ratio^(j-k), hence a_k=1 and all later ratios equal ratio.
    k = dimension - 2
    require(ratio > 1 and k >= 1 and 0 < width < 1 and thickness > 0)
    require((1-width)**exponent.numerator <= power_upper**exponent.denominator)
    angle_lower = (1-1/exponent)*(1-width)*(1-power_upper)/(width+thickness)
    if k <= 22:
        first = 2*ratio**(1-k)/width
    else:
        partial = sum(comb(k, j)*(ratio-1)**j for j in range(23))
        require(partial > 2/width)
        first = ratio  # Upper bound, not an equality here.
    excess_upper = first + (k-1)*ratio + 2 + thickness - dimension
    gap_lower = angle_lower - excess_upper
    require(gap_lower > target)
    print("negative witness", dimension, exponent, "gap >=", gap_lower)


def lines(shape, axis):
    result = defaultdict(set)
    for point in shape:
        result[point[:axis]+point[axis+1:]].add(point[axis])
    return result


def is_bad(row):
    return bool(row) and len(row) < max(row)+1


def double_price(bottom, axis):
    # Integer cells [j,j+1]; twice the original projection price.
    return sum(len(row)**2 + sum(2*j+1 for j in row)
               for row in lines(bottom, axis).values())


def walls(shape, source, target):
    rows = lines(shape, source)
    bad = [point for point, row in rows.items() if is_bad(row)]
    axis = target - int(source < target)
    return double_price(rows, axis) + double_price(bad, axis)


def gap_count(row):
    return max(row)+1-len(row) if row else 0


def layer_account(layer, n, side):
    # In a layer, coordinate 0 is y, the next coordinates are z_1,...,w.
    for i in range(1, n-1):
        require(not any(is_bad(row) for row in lines(layer, i).values()))
    rows = lines(layer, 0)
    for base, row in rows.items():
        if not is_bad(row):
            continue
        prefix = next(j for j in range(side) if j not in row)
        # The rest of the current bad cell also counts to the right of z.
        available = base[0]+1+sum(is_bad(rows.get((j,)+base[1:], ()))
                                for j in range(base[0]+1, side))
        for y in row:
            if y > prefix:
                length = sum((y, j)+base[1:] in layer for j in range(side))
                require(available >= length)
    main = sum(walls(layer, i, i+1) for i in range(n-2))
    bottom = set(lines(layer, n-2))
    holes = sum(gap_count(row) for row in rows.values())
    # A hole can be charged at most 1; here even that larger charge works
    # on the small test grids.  The theorem uses the actual kernel bound.
    value = main + 4*side*len(bottom) - 2*n*len(layer) - 2*holes
    require(value >= 0)
    return value, bottom, holes


def check_shape(faces, side, missing=()):
    n = len(faces)
    shape = set(product(range(side), repeat=n))
    lower = holes = 0
    for i, layers in enumerate(faces):
        extensions = defaultdict(int)
        for x, layer in enumerate(layers, side):
            for point in layer:
                p = (x,)+point
                shape.add(p[-i:]+p[:-i])
            value, bottom, count = layer_account(layer, n, side)
            lower += value
            holes += count
            for base in bottom:
                extensions[base] += 1
        lower += 2*sum(g*g for g in extensions.values())
    total = sum(walls(shape, i, (i+1) % n) for i in range(n)) - 2*n*len(shape)
    # Independently count holes in the actual full-cycle rows, cut at each
    # predecessor's upper cell endpoint.  No uncut holes after that count.
    seen = 0
    for j in range(n):
        predecessor = (j-1) % n
        index = predecessor - int(j < predecessor)
        for base, row in lines(shape, j).items():
            seen += gap_count({r for r in row if r <= base[index]})
    require(seen == holes)
    added = len(shape)-side**n
    require(total-2*holes >= lower)
    require(n*side**n*lower >= 2*added*added)
    shape.difference_update(missing)
    new_main = 0
    square_budget = 0
    for j in range(n):
        i = (j-1) % n
        new_main += walls(shape, i, j)
        projection = lines(lines(shape, i), j-int(i < j))
        for base in product(range(side), repeat=n-2):
            projected = projection.get(base, ())
            a = side-sum(x < side for x in projected)
            g = sum(x >= side for x in projected)
            square_budget += g*g-g*a+a*a-2*side*a
    # With p=6, every newly revealed empty cell can be charged at most
    # 5/6 per direction.  Keep the larger envelope for previously empty cells.
    lost_volume = len(missing)
    residual = 3*(new_main-2*n*len(shape)-2*holes)-5*n*lost_volume
    require(residual >= 6*square_budget+n*lost_volume)


def grid_checks():
    # All choices in three dimensions: two interior cells in each direction,
    # one exterior cell per face, and two independent prefix heights per layer.
    layers = [{(y,z) for y in range(2) for z in range(heights[y])}
              for heights in product(range(3), repeat=2)]
    for faces in product([(layer,) for layer in layers], repeat=3):
        check_shape(faces, 2)
    print("three-dimensional grid, exhaustive:", len(layers)**3)

    # Two independent exterior layers per face in dimension four.  The second
    # one need not lie inside the first.  Generate every possible 2-by-2 ideal.
    ideals = [{(a,b) for a in range(2) for b in range(heights[a])}
              for heights in product(range(3), repeat=2) if heights[0] >= heights[1]]
    require(len(ideals) == 6)
    rng = Random(20261227)

    def choose_layer():
        return {(y,a,b) for y in range(2) for a,b in rng.choice(ideals)}

    core = list(product(range(2), repeat=4))
    for _ in range(512):
        faces = [(choose_layer(), choose_layer()) for _ in range(4)]
        missing = rng.sample(core, rng.randrange(len(core)+1))
        check_shape(faces, 2, missing)
    print("four-dimensional two-layer grid with core deletions, sampled:", 512)


if __name__ == "__main__":
    witness(12, Q(6), Q(11,100), Q(4,3), Q(1,2000), Q(89,100)**6, Q(1,100))
    witness(130881, Q(203,40), Q("0.10949"), Q("1.000022196849611"),
            Q(1,10**13), Q("0.55515839789288"), Q(1,10**10))
    grid_checks()
