"""Finite-radius checks for ring.md and the construction in ring-defects.md.

Python 3.11+, standard library. --full rechecks the complete small-size table
by rotation-class enumeration through 29. No floating point or assert.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial

from verify_ring import costs, product_score, top_three, UNIT
from verify_winding import PI, log_bounds, require


def exp_lower(n):
    return sum(Q(n**j, factorial(j)) for j in range(46))


def budgets(k, c, d, inv_sum, z):
    inner = (k-1)*d**2/(2*(c-d**2))
    outer = k*d/(2*(1-d))
    a = d**2/c
    require(0 < a < Q(1, 2) and 0 < d < Q(1, 2), "collars")
    error = 4*z/PI.lo*(d/((1-d)*(1-2*d)) + inv_sum*d**2/((1-a)*(1-2*a)))
    return inner, outer, error


def check_general():
    require(3 < PI.lo < PI.hi < Q(22, 7), "pi")
    require((1-Q(1, 900))**3*128**3 > Q(22, 7)**3*2**16, "density constant")
    # t >= 24 and k <= t/8. t^r exp(-t) decreases there, r <= 3.
    x = 1/exp_lower(24)
    require(24**3*x/8 < Q(1, 100), "general budget")
    a = 24*x**2/32  # upper bound d^2/c
    # Divide the two collar errors by t*d; use Z/t <= 7/6.
    inner = 24*x/(512*(1-a))
    error = 4*Q(7, 6)/PI.lo*(1/((1-x)*(1-2*x)) +
                               (24**2*x/256)/((1-a)*(1-2*a)))
    require(2*(inner+error) < 8, "scaled error")
    require(24*x*inner < Q(1, 10) and 24*x/(16*(1-x)) < 1, "reference")
    # log(k/2) < k/2 <= t/16; 5t/2-k >= 19t/8.
    require(Q(3, 2)*(2-Q(1, 16)) > Q(7, 3) and
            Q(19, 8) > Q(7, 3)+error*x, "high winding and imbalance")
    require(Q(4, 3)*(1-(4*PI.hi/25)**2/6) > Q(127, 100), "d4/d3")
    require(1-(3*PI.hi/50)**2/2 > Q(98, 100) and
            2*(1-(PI.hi/25)**2/2)*Q(98, 100) > Q(127, 100), "remaining B")
    require(5*25/(4*PI.hi) > Q(4, 5)*12 and
            27 > (Q(8, 5)*PI.hi)**2, "new A pair")
    require(log_bounds(Q(1016, 1000)).lo > Q(1, 100*25**2), "swap gain")
    print("PASS: uniform estimates, swap for odd k >= 25, density constant.")


def worst_half_sum(weights, width):
    return Q(sum(max(abs(x), abs(x+width)) for x in weights[1:]), 2*UNIT)


def check_thirteen(weights, width, lengths, best):
    require(lengths[1].lo > Q(2, 5) and worst_half_sum(weights, width) < 3,
            "13: chords")
    t = log_bounds(460)
    z = t-Q(14, 100)
    d = Q(1, 460)
    inv_sum = Q(13, 2)*sum(Q(1, j) for j in range(1, 7))
    require(inv_sum < 16 and d**3 > Q(1, 10**8) and 1 < z.lo <= z.hi < 6,
            "13: parameters")
    inner, outer, err = budgets(13, Q(2, 5), d, 16, Q(6))
    require(outer < t.lo/2-3 and inner < 16*d**2 and err < Q(174, 10000),
            "13: collar errors")
    require(Q(3, 2)*(2*t.lo-log_bounds(5).hi) > 2*z.hi and
            Q(5, 2)*t.lo-3 > 2*z.hi+err, "13: eliminate rivals")
    score, second = best[0][1], best[1][1]
    require(score.hi < -Q(289, 1000) and t.hi+score.hi/2+inner < z.lo,
            "13: reference")
    require(2*(err+inner) < Q(35, 1000) < Q(35463553810957550, 10**18)
            < second.lo-score.hi, "13: strict separation")
    print("PASS: k=13, d <= 1/460, including epsilon <= 10^-8.")


def check_small(full):
    d = Q(1, 400000000)
    require(exp_lower(20)*d > 1, "finite range d")
    z = Q(203, 10)
    inner, outer, err = budgets(29, Q(1, 5), d, 28*5, z)
    require(Q(3, 2)*(40-log_bounds(10).hi) > 2*z and 50-8 > 2*z+err,
            "small k: eliminate rivals")
    require(outer < 2 and Q(55, 200)+inner < Q(3, 10) and
            2*(err+inner) < Q(1, 10**6), "small k: budget")
    count = covered = 0
    for k in range(3, 30, 2):
        weights, width, lengths = costs(k)
        require(lengths[1].lo > Q(1, 5) and worst_half_sum(weights, width) < 8,
                ("chord estimates", k))
        r = int(k >= 13)+int(k >= 27)
        word = "0"+"01"*(k//2-2*r)+"0011"*r
        require(product_score(word, lengths).hi < Q(55, 100), ("reference", k))
        if full or k <= 15:
            size, best = top_three(k, weights, width)
            count += size
            covered += k*size
            require(best[0][0] == word, ("winning word", k))
            if size > 1:
                require(best[1][1].lo-best[0][1].hi > Q(14, 1000), ("gap", k))
            if k == 13:
                check_thirteen(weights, width, lengths, best)
    if full:
        require((count, covered) == (3707851, 104647629), "table size")
    print("PASS: odd k <= 29, t >= 20; word & gap enumeration through",
          29 if full else 15, f"({count} classes).")


def check_rounding(k):
    m, b = k//2, (k//2)%2
    # All variables in the difference identities are scaled by k.
    def offset(j):
        return m+b-2*j

    n = [(4*j*(j-b)-offset(j)+2*k)//(4*k) for j in range(m+1)]
    require(n[0] == 0 and n[-1]*2 == m-b, ("endpoints", k))
    signs = [1]
    v = [0]
    for j in range(1, m+1):
        s = 2*(n[j]-n[j-1])-1
        signs.extend((s, -s))
    require(set(signs) == {-1, 1} and sum(signs) == 1, ("balance", k))
    u = 0
    for s in signs:
        u += k*s-1
        v.append(v[-1]+u-(m-b))
    require(u == v.pop() == 0 and 3*max(map(abs, v)) <= 4*k, ("centering", k))
    for j in range(m+1):
        even = 2*k*n[j]-2*j*(j-b)
        require(v[2*j] == even and v[(2*j+1)%k] == even+offset(j), ("pair", k, j))
    for i in range(k):
        require(v[(i+1)%k]-2*v[i]+v[i-1] == k*signs[i]-1, ("cyclic", k, i))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    check_general()
    check_small(parser.parse_args().full)
    for length in range(3, 502, 2):
        check_rounding(length)
    print("PASS: centered rounding and cyclic differences for odd k <= 501.")
