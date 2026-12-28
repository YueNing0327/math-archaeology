"""Integer dimensions and formal Airy recurrences for ring-edge-capacity.md.

No numeric MZV fitting. All formal series are over Q, truncated by degree.
Only the standard library and the local sparse generator are used.
"""
from fractions import Fraction as Q
from math import comb, prod

from generate_ring_edge_zeta import local_series


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def monomials(degrees, order):
    counts = [1]+[0]*order
    for d in degrees:
        for n in range(d, order+1):
            counts[n] += counts[n-d]
    return counts


def check_dimensions(order=100):
    log_derivative = [0, 0, 2, 3]+[0]*(order-3)
    dimension = [0]*(order+1)
    for w in range(1, order+1):
        if w >= 4:
            log_derivative[w] = log_derivative[w-2]+log_derivative[w-3]
        proper = sum(i*dimension[i] for i in range(1, w) if w % i == 0)
        dimension[w], rem = divmod(log_derivative[w]-proper, w)
        require(not rem and dimension[w] >= 0, ("Euler transform", w))
    # Cross-check by expanding the product, not by logarithmic differentiation.
    expanded = [1]+[0]*order
    for w in range(1, order+1):
        if dimension[w]:
            factors = [comb(dimension[w]+j-1, j) for j in range(order//w+1)]
            expanded = [sum(expanded[n-j*w]*factors[j] for j in range(n//w+1))
                        for n in range(order+1)]
    hoffman = [1, 0, 1]+[0]*(order-2)
    for w in range(3, order+1):
        hoffman[w] = hoffman[w-2]+hoffman[w-3]
    require(expanded == hoffman, "Hoffman series")

    partitions = monomials(range(1, order+1), order)
    m = monomials([1, 2, 2, 3], order)
    n = monomials([1, 1, 2, 2], order)
    for j in range(order+1):
        require(n[j] == sum(m[max(0,j-2):j+1]), ("paired responses", j))
        require(m[j] == sum(1+(j-2*a-3*c)//2 for c in range(j//3+1)
                            for a in range(1+(j-3*c)//2)), ("lattice", j))
        require(72*m[j] <= (j+7)**3, ("volume", j))

    first_raw = first_single = first_joined = None
    for w in range(3, order+1):
        bound = sum(m[max(0,w-7):w])
        single = bound+w % 2
        joined = bound+(w//2 if w % 2 else 1)
        together = sum(dimension[w::-2])
        if first_raw is None and dimension[w] > sum(partitions[:w])+w % 2:
            first_raw = w
        if first_single is None and dimension[w] > single:
            first_single = w
        if first_joined is None and together > joined:
            first_joined = w
        if w == 42:
            require((together, bound, joined) == (7991, 7231, 7232), "even prefix")
            print("Even weights <=42:", together, "-", joined, "=", together-joined)
        if w == 47:
            shallow = sum(comb(w-2, j) for j in range(3))
            require((dimension[w], bound, shallow, dimension[w]-bound-shallow)
                    == (11687, 10131, 1036, 520), "adding all depths up to three")
        if w in (47, 48, 60):
            print("Weight", w, ":", dimension[w], "-", single, "=", dimension[w]-single)
        if w >= 47:
            require(dimension[w] > single, ("single weight", w))
        if w == 83:
            require((dimension[w], sum(partitions[:w])+1) == (164879269, 161734222),
                    "partition bound")
    require((first_raw, first_single, first_joined) == (83, 47, 42), "bound crossings")

    low, high = Q(13, 10), Q(4, 3)
    for w in (2, 3, 4):
        require(low**w/2 <= log_derivative[w] <= 3*high**w, ("seeds", w))
    require(low+1 > low**3 and high+1 < high**3, "inductive growth")
    require(12*high**30 < low**60/4 and high < low**2, "proper divisor tail")
    require(low**60/240 > 1+Q(7*66**3, 72) and low*60/61 > Q(67, 66)**3,
            "exponential beats cubic")
    print("PASS: integer dimensions and exact comparison from weight 60 on.")


def check_series(order=32, max_index=19):
    # Input: the sparse generator's local Airy product before homogenization.
    entries, _ = local_series(order)
    def zero():
        return [Q(0)]*(order+1)

    def scale(u, c):
        return [c*a for a in u]

    def add(*vectors):
        return [sum(row) for row in zip(*vectors)]

    def mul(*vectors):
        result = zero()
        result[0] = Q(1)
        for u in vectors:
            buf = zero()
            for i, a in enumerate(result):
                if a:
                    for j, b in enumerate(u[:order+1-i]):
                        if b:
                            buf[i+j] += a*b
            result = buf
        return result

    one = mul()
    e = zero()
    e[1] = Q(1)
    sig = [zero() for _ in range(max_index+1)]
    for degree, exponent, value in entries:
        if exponent <= max_index:
            sig[exponent][degree] += value   # e^i S_i
    s = sig[0]
    d, t = mul(s,s), mul(e,s)
    b = mul(d,t)
    B = [one]+[mul(sig[i], *([s]*(i-1))) for i in range(1, max_index+1)]
    require(scale(B[2],4) == add(mul(B[1],B[1]),d,scale(one,-1)), "Wronskian")
    for i in range(max_index-2):
        require(scale(B[i+3],prod(range(i+1,i+4))) ==
                add(scale(mul(d,B[i+1]),i+1),scale(mul(b,B[i]),-i-Q(1,2))),
                ("Airy recurrence", i))

    # Direct evaluation of both response series S_{p+3}/2, J_{p+3}.
    ratios = [Q(1)]
    for l in range(1, order//2+1):
        k = 3*l
        ratios.append(ratios[-1]*Q(4*k*(k-1)*(k-2),4*k+2))
    for branch in ("half", "integer"):
        W = []
        for p in range(max_index-2):
            r = p+3
            if branch == "half":
                # Recover S_r from e^r S_r; multiplication by e^(r-1)
                # requires one extra input order in principle. For the
                # even 'order' here, extend by an independent Taylor term.
                raw = zero()
                for l in range((order-r+1)//2+1):
                    rising = prod(3*l+Q(1,2)+j for j in range(r))
                    raw[2*l] = s[2*l]*rising/(2*prod(range(1,r+1)))
            else:
                raw = zero()
                for l, ratio in enumerate(ratios):
                    raw[2*l] = ratio*comb(r+3*l,r)
            W.append(mul(raw,*([t]*(p+2))))
            if p < 3:
                continue
            correction = (zero() if branch == "half" else
                          scale(mul(d,*([t]*p)), -Q(1,2)))
            require(scale(W[p],prod(range(p+1,p+4))) ==
                    add(scale(mul(d,W[p-2]),p+1),scale(mul(b,W[p-3]),-p-Q(1,2)),
                        correction), ("paired recurrence", branch, p))
    print("PASS: rational Wronskian, Airy and paired recurrences through degree", order)


if __name__ == "__main__":
    check_dimensions()
    check_series()
