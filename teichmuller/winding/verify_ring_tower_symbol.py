"""Momentum symbols of arbitrarily nested endpoint-blind cuts, over the integers."""
from math import prod
from functools import lru_cache
from verify_ring_order_two import conditions, expand, require


P = expand(conditions())
PRIME = 211


@lru_cache(None)
def leading(i, m):
    # Suppress a_m (15/32)^i, where a_3=-1/3 and a_5=-1/5.
    return m+4*i, 4*i, prod(3*m-8*k for k in range(i))


def bracket(v, w):
    # Suppress a factor 3/2 for every bracket outside the three chains.
    d, h, a = v
    e, k, b = w
    return d+e-1, h+k+1, a*b*(d*k-e*h)


def normalized(i):
    result = 0
    for (s, t, u), factor in P.items():
        d, h, v = bracket(leading(i+s, 3), bracket(leading(t, 3), leading(u, 5)))
        require((d, h) == (109+4*i, 102+4*i), "homogeneity")
        result += factor*v
    return result


def check_base():
    require(len(P) == 216 and {sum(x) for x in P} == {25}, "path polynomial")
    require(max(x[0] for x in P) == 19, "degree in x")
    vals = [normalized(i) for i in range(31)]
    require(vals[0] == -8291888933551446614494047596419832064000000, "initial")
    pol = []
    for i, v in enumerate(vals):
        q, rem = divmod(v, leading(i, 3)[2])
        require(rem == 0, "integer polynomial")
        pol.append(q)
    require(pol[0] < 0 and pol[1] < 0, "first two")
    diffs = pol[2:]
    for _ in range(21):
        require(diffs[0] > 0, "positive Newton coefficients")
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    require(not any(diffs), "degree 20")
    print("PASS: all nonnegative shifts by finite differences of the degree-20 factor.")
    require(all(v % PRIME for v in vals), "unit seeds")
    print("Seed residues at 211:", [v % PRIME for v in vals])


def check_weights():
    # Check the entire residue rectangle, not a sample of large weights.
    options = {R: [] for R in range(32, 243)}
    for i in range(1, 31):
        for u in range(13):
            for v in range(13-u):
                weight = 8*i+3*u+5*v
                if weight in options:
                    options[weight].append((i, u, v))
    hits = 0
    for r in range(PRIME):
        for R, rows in options.items():
            for i, u, v in rows:
                h = 103*r-1+4*i
                d = 108*r+1+4*i+2*u+4*v
                require(d+h+u+v == 211*r+R, "total degree")
                if d % PRIME and (-h) % PRIME >= u+v:
                    hits += 1
                    break
            else:
                raise ArithmeticError(("missing residue", r, R))
    require(hits == PRIME**2, "complete")
    print("PASS: all", hits, "residue classes at the same rational initial momentum.")


if __name__ == "__main__":
    check_base()
    check_weights()
