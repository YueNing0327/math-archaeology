"""Finite arithmetic checks for ring-embed.md. Python 3.11+.

Run python -B verify_ring_embed.py beside verify_winding.py.
Integers throughout, plus directed rational intervals for the logarithms.
No assertion of optimality in the finite checks.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from verify_winding import PI, Interval, log_bounds, require, show


def constants():
    margin = Interval(800, 800)/(81*PI*PI)
    margin = Interval(log_bounds(margin.lo).lo, log_bounds(margin.hi).hi)
    h = 100000
    require(margin.lo > Q(7, 10000) > Q(56, 3*h), "interior budget")
    require(2*log_bounds(Q(81, 80)).lo > Q(4, h), "exterior budget")
    require(log_bounds(Q(10, 9)).hi*2 < log_bounds(2).lo,
            "block end bound")
    require(33+Q(3, 4)+8*log_bounds(2).hi+Q(1, 10) < 40, "peak loss")
    require(2*(2*h+8)+24 < 8*h, "guard clearance")
    require(Q(4, 1000) < Q(1, 10), "slope clearance")
    print("Four-block strict margin:", show(margin, 12))


class Quadratic:
    """Random access to a finite cyclic array, k times its primitive,
    and optionally the replacement of one 24-site core. No length-k table.
    """
    def __init__(self, k):
        require(k % 2 == 1, "odd length")
        self.k = k
        self.m = k//2
        self.b = self.m % 2
        self.center = (self.m+self.b)//2
        self.flip = set()

    def rounded(self, j):
        return (2*j*(j-self.b)+self.k)//(2*self.k)

    def sign(self, i):
        i %= self.k
        if i == 0:
            return 1
        j = (i+1)//2
        s = 2*(self.rounded(j)-self.rounded(j-1))-1
        s = s if i % 2 else -s
        return -s if (i in self.flip or i-1 in self.flip or
                      i-2 in self.flip or i-3 in self.flip) else s

    def height(self, i):
        i %= self.k
        j, odd = divmod(i, 2)
        v = 2*self.k*self.rounded(j)-2*j*(j-self.b)+odd*(self.m+self.b-2*j)
        return v-2*self.k if i-1 in self.flip or i-2 in self.flip else v

    def check_primitive(self, i):
        require(self.height(i-1)+self.height(i+1)-2*self.height(i)
                == self.k*self.sign(i)-1, (self.k, i, "second primitive"))

    def original_start(self):
        j = self.center
        start = 2*j-1 if self.sign(2*j-1) == 1 else 2*j+1
        require(all(self.sign(start+i) == (1, -1, -1, 1)[i % 4]
                    for i in range(-12, 36)), (self.k, "periodic center"))
        return start


def check_core():
    codes = []
    for x, y, z in product((1, -1), repeat=3):
        codes.append(((x, x, y, y, z, z), False))
    for x, y in product((1, -1), repeat=2):
        codes.append(((x, -1, -1, y, 1, 1), True))
    for bits in product((1, -1), repeat=6):
        stream = [1, 1]
        for x, y in zip(bits[::2], bits[1::2]):
            stream.extend((x, -1, -1, y, 1, 1))
        stream.extend((1, 1))
        require(all(stream[j] in (stream[j-1], stream[j+1])
                    for j in range(1, len(stream)-1)), (bits, "isolated block"))
        require(sum(a != b for a, b in zip(stream, stream[1:])) == 6,
                (bits, "three cores"))

    tests = 0
    for k in (65537, 65539, 65541, 65543, 65545, 65547, 65549, 65551):
        ring = Quadratic(k)
        start = ring.original_start()
        base = sum(ring.sign(i) == ring.sign(i-1) for i in range(k))
        require(base == 2*((k+6)//8)-1, (k, "reference count"))
        for code, guarded in codes:
            ring.flip = {start+4*j for j, c in enumerate(code) if c == -1}
            full = (1,)+code+(1,)
            require(all(full[j] in (full[j-1], full[j+1]) for j in range(1, 7)),
                    (k, code, "isolated block"))
            changed = sum(x != y for x, y in zip(full, full[1:]))
            if guarded:
                require(changed == 2, (k, code, "guarded edge count"))
            local = [ring.sign(i) for i in range(start-1, start+25)]
            require(sum(local[1:-1]) == 0 and
                    sum(a == b for a, b in zip(local, local[1:])) == 13-changed,
                    (k, code, "core mass and edge count"))
            for i in range(start-3, start+27):
                ring.check_primitive(i)
            tests += 1
    print("Finite central cores:", tests, "plus 64 three-core guarded streams")


def check_peak(ring, eps):
    """Use 9 >= 1+osc(V) as the bound C; verify the peak proof locally."""
    k = ring.k
    length = isqrt(900*k-1)+1
    near, far = k//(10*length), length//4
    require(100*length <= k and 10 <= near < far, "peak scale")
    require(Q(3, near)+Q(3*far, k)+8*log_bounds(2).hi*Q(length, k)+Q(18, far)
            <= Q(40*length, k), "numerical loss")

    def tau(n):
        return 1 if n % 2 == 0 else -1

    def weighted(n):
        # 4k times (eps V - W), with W = -tau/4.
        return 4*eps*ring.height(n)+k*tau(n)

    start = (eps*((weighted(1)-weighted(0)+2*eps+2)//4)) % (2*k)
    residue = (weighted(start+1)-weighted(start)+2*eps+4*k) % (8*k)-4*k
    require(abs(residue) <= 2, "phase mesh")
    center = 2*eps*length
    base = weighted(start)

    def scaled(j):
        return weighted(start+j)+2*eps*j*j-residue*j-base

    peak = None
    index = None
    for j in range(center-length, center+length+1):
        value = weighted(start+j)
        require((value+2*eps*j*j-residue*j-base) % (8*k) == 0,
                (k, j, "even integer level"))
        score = value-(j-center)**2
        if peak is None or score > peak:
            peak, index = score, j
    require(2*abs(index-center) < length, "interior maximum")
    require(scaled(index-1) == scaled(index)-8*k and
            scaled(index+1) == scaled(index), "unit stair")
    site = start+index+1
    require(tau(site) == -1 and eps*ring.sign(site-1) == -1,
            "first upper site and the next odd correction")
    for j in (site-1, site, -1, 0, k):
        ring.check_primitive(j)
    for ell in range(1, far+1):
        actual = eps*(ring.height(site-ell)+ring.height(site+ell)-2*ring.height(site))
        if ell <= near:
            limit = ell*ell-k*(ell % 2+2*(ell >= 2))
            require(actual <= limit, (k, eps, ell, "peak near field"))
        else:
            require(2*actual <= ell*ell+16*length, (k, eps, ell, "far field"))
    return site % k


def main():
    constants()
    check_core()
    for k in (9100001, 16777217, 67108863):
        ring = Quadratic(k)
        start = ring.original_start()
        ring.flip = {start+4*j for j in (0, 1, 2)}
        sites = [check_peak(ring, eps) for eps in (1, -1)]
        print("k =", k, "two certified peak-test sites =", sites)
    print("PASS: finite arithmetic checks; no optimizer enumeration.")


if __name__ == "__main__":
    main()
