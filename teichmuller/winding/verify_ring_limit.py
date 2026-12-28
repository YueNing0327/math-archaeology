"""Finite checks for ring-limit.md. Python 3.11+, standard library.

Run python -B verify_ring_limit.py beside verify_ring.py and verify_winding.py.
No floating-point arithmetic, approximations to infinite random laws, or
assertions about which odd-ring words optimize the original objective.
"""
from fractions import Fraction as Q
from math import isqrt

from verify_ring import chord
from verify_winding import PI, Interval, ceiling, log_bounds, require, show


def count_edges(word):
    return sum(x == word[i-1] for i, x in enumerate(word))


def check_quadratic(k, z):
    m = k//2
    b = m % 2
    h = isqrt(isqrt(k//16))

    def rounded(j):
        return (4*j*(j-b)-z*(m+b-2*j)+2*k)//(4*k)

    def height(i):
        # k times the second primitive; works at negative indices too.
        j, parity = divmod(i, 2)
        return 2*k*rounded(j)-2*j*(j-b)+parity*(m+b-2*j)

    values = [rounded(j) for j in range(m+1)]
    require(values[0] == 0 and values[-1] == (m-b)//2, (k, z, "endpoints"))
    word = [1]
    for j in range(1, m+1):
        sign = 2*(values[j]-values[j-1])-1
        word.extend((sign, -sign))
    require(sum(word) == 1 and set(word) == {-1, 1}, (k, z, "mass"))
    if k >= 19:
        center = (m+b)//2
        require(values[center] == (k+6)//16 and
                values[center+1] == (k+14)//16, (k, z, "middle"))
        require(count_edges(word) == 2*((k+6)//8)-1, (k, z, "edge count"))
    if k < 65:
        return
    primitive = [height(i) for i in range(k)]
    require(all(primitive[(i-1) % k]+primitive[(i+1) % k]-2*primitive[i]
                == k*sign-1 for i, sign in enumerate(word)), (k, z, "primitive"))
    for r in range(-h-1, h+2):
        require(rounded(r) == 0 and rounded(m+r) == (m-b)//2+r,
                (k, z, r, "seam rounding"))
        for parity in (0, 1):
            i = 2*r-1+parity
            require(height(i) == height(k+i), (k, z, i, "seam primitive"))
    for p in range(1, h+1):
        require(all(abs(rounded(j+p)+rounded(j-p)-2*values[j]) <= 1
                    for j in range(m+1)), (k, z, p, "curvature"))
    for shift in range(1, 2*h+2):
        bound = k*(2+shift % 2)+shift*shift
        require(all(abs(primitive[(i-shift) % k]+primitive[(i+shift) % k]-2*v)
                    <= bound for i, v in enumerate(primitive)),
                (k, z, shift, "shifted second difference"))


def logarithm(box):
    return Interval(log_bounds(box.lo).lo, log_bounds(box.hi).hi)


def square_root(n):
    scale = 10**32
    low = isqrt(n*scale**2)
    return Interval(Q(low, scale), Q(low+1, scale))


def check_constants():
    log4 = logarithm(Interval(4, 4)/PI)
    limit = logarithm(Interval(16, 16)/PI)

    def g(i):
        return log_bounds(abs(i) or Q(1, 2))

    def overlap(left, right, label):
        require(left.lo <= right.hi and right.lo <= left.hi and
                max(left.hi, right.hi)-min(left.lo, right.lo) < Q(1, 10**24),
                label)

    for i in (-1, 2):
        value = (log4 if i % 2 else -log4)+2*(g(i-1)-g(i))
        overlap(value, limit if i == -1 else -limit, (i, "isolated pair"))

    ratio = -square_root(3)+3
    background = logarithm(Interval(8, 8)/PI)
    boost = 2*logarithm(ratio)
    floor = -logarithm(2*PI)
    top = background+boost
    require((ratio*PI).hi < 4, "strict oscillation margin")
    require(2*log_bounds(Q(4, 3)).hi < background.lo and
            Q(16, 81) < boost.lo, "interior of a switched block")
    require(floor.hi < -background.hi and top.hi-floor.lo < 2*limit.lo,
            "free blocks inside the reference budget")
    overlaps = []
    for j in range(4, 8):
        def sine(t):
            return chord(12, min(t, 12-t))/2
        overlaps.append(2*logarithm(sine(j-1)*sine(j-2)/(sine(j)*sine(j-3))))
    require(overlaps[0].hi < 2*background.lo and
            all(s.hi < t.lo for t, s in zip(overlaps, overlaps[1:])),
            "periodic exterior boost")
    overlap(overlaps[1], boost, "3 - sqrt(3)")
    print("Reference oscillation:", show(2*limit, 12))
    print("Free-block upper bound:", show(top-floor, 12))
    return floor, top


def check_periodic(blocks, floor, top):
    # Repeat a length-n word indefinitely, NOT an n-ring with diagonal
    # log(sin(pi/n)). The infinite periodic diagonal is log(pi/n).
    n = 12*blocks
    scale = 10**26
    kernels = [logarithm(PI/n)]
    kernels.extend(logarithm(chord(n, min(i, n-i))) for i in range(1, n))
    values = [(v.lo*scale)//1 for v in kernels]
    width = max(ceiling(v.hi*scale)-low for low, v in zip(values, kernels))
    require(width <= 2, (n, "periodic log precision"))
    # The analytic bounds use an infinite sea of switched blocks to
    # attain their upper endpoint. Allow 10^-22 for endpoint rounding.
    tolerance = Q(1, 10**22)
    low_target = (floor.lo-tolerance)*scale
    high_target = (top.hi+tolerance)*scale
    for mask in range(1 << blocks):
        word = [1, -1, -1, 1]*(3*blocks)
        for a in range(blocks):
            if mask & (1 << a):
                for j in range(12*a, 12*a+4):
                    word[j] *= -1
        require(sum(word) == 0 and count_edges(word) == n//2-2*mask.bit_count(),
                (blocks, mask, "free edge count"))
        field = [sum(w*values[i-j] for j, w in enumerate(word)) for i in range(n)]
        error = width*n
        require(low_target <= min(field)-error and max(field)+error <= high_target,
                (blocks, mask, "periodic product bounds"))
        if mask == (1 << blocks)-1:
            require(abs(Q(max(field), scale)-top.lo) <= tolerance,
                    (blocks, "sharp upper endpoint"))
    return 1 << blocks


def main():
    sizes = list(range(3, 2048, 2))+[4095, 8193, 16385, 65537]
    for k in sizes:
        for z in (0, 1):
            check_quadratic(k, z)
    print("Quadratic words:", 2*len(sizes), "checks through selected k =", max(sizes))
    floor, top = check_constants()
    checked = sum(check_periodic(b, floor, top) for b in range(1, 8))
    print("PASS:", checked, "periodic free-block configurations; finite checks only.")


if __name__ == "__main__":
    main()
