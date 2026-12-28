"""Mirror-energy checks for ring-next-center.md and ring-next-gain.md.
Python 3.11+, standard library. Use --size 403 to descend on a selected odd ring.
The auxiliary stable configuration is not asserted to be the best word.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product, groupby

from verify_ring import UNIT, costs
from verify_ring_next_trials import Trial
from verify_winding import LOG2, PI, log_bounds, require, show


def constants():
    x = PI.hi/35
    twow = Q(117, 1000)
    require(-log_bounds(1-x*x/2).lo < Q(5, 1000), "w1")
    for r, cap in ((3, Q(13, 100)), (4, Q(69, 1000))):
        y = 1/(r*(1-(r*x)**2/6))**2
        require(y < twow and -log_bounds(1-y).lo < cap, "w3 and w4")
    require(Q(9, 8)*(1-twow)/(1-twow/2) > Q(21, 20), "mirror gap")
    require(2*log_bounds(4/PI.lo).hi+2*Q(69, 1000) < Q(63, 100), "center tilt")
    lower = (2*log_bounds(10).hi+2*LOG2.hi+3*Q(63, 100))/5
    require(lower < Q(158, 100) < log_bounds(16/PI.hi).lo-Q(8, 1000),
            "five-site budget")
    require(Q(1, 4)-Q(7, 48**2) > Q(1, 5), "longest run")


def signs(k, bits):
    right = [1] if k % 4 == 3 else []
    for s in bits[1:]:
        right.extend([s, -s])
    return [-1 if k % 4 == 3 else 1]+right+right[::-1]


class Mirror:
    field = Trial.field
    log_gain = Trial.log_gain

    def __init__(self, k):
        self.k, self.h, self.b = k, k//4, (k//2)%2
        require(k % 2 and k >= 33, "use odd k >= 33")
        w, width, _ = costs(k)
        self.g = [-a for a in w]
        self.g[0] = self.g[1]-int(UNIT*LOG2.lo)
        require(width <= 2 and UNIT*(LOG2.hi-LOG2.lo) < 1, "kernel error")
        self.margin = 32*k**3  # outward margin on scaled energy changes

    def proposals(self, bits, u):
        """Return delta energy/4 scaled by k*UNIT. Include both end types."""
        k, h, b, g = self.k, self.h, self.b, self.g
        prefix = [0]
        for i in range(h+1):
            left = 2*i+b
            prefix.append(prefix[-1]+2*(u[left]+u[left+1]))
        for p in range(h+1):
            for q in range(p, h+1):
                if p == 0 and q == h:
                    continue
                if p and q < h and bits[p] == bits[q+1]:
                    continue
                eps = bits[p] if p else -bits[q+1]
                total = prefix[q+1]-prefix[p]
                a, z = 2*p+b, 2*q+b+1
                if p == 0:
                    total += (2*b-1)*u[0]
                    energy = 2*(g[2*z+1]-g[0])
                elif q == h:
                    total -= 2*u[k//2]
                    energy = 2*(g[2*a-1]-g[0])
                else:
                    energy = (4*(g[z-a+1]-g[0])+
                              2*(g[2*a-1]+g[2*z+1]-2*g[a+z]))
                yield k*energy-eps*total, p, q, eps

    def move(self, bits, p, q):
        updated = bits.copy()
        if p:
            updated[p] *= -1
        if q < self.h:
            updated[q+1] *= -1
        return updated

    def audit(self):
        k, h, b = self.k, self.h, self.b
        kernel = [self.g[i-1]+self.g[(i+1)%k]-2*self.g[i] for i in range(k)]
        count = 0
        for choices in product([-1, 1], repeat=h):
            bits = [0, *choices]
            word = signs(k, bits)
            u = self.field(word)
            for j in range(1, h+1):
                for i in (2*j+b-2, 2*j+b-1):
                    require(bits[j]*(u[i+2]-u[i]) > self.margin, "chain direction")
            for change, p, q, eps in self.proposals(bits, u):
                sites = set(range(2*p+b, 2*q+b+2))
                sites.update({(-i)%k for i in sites})
                if p == 0:
                    sites.add(0)
                direct = sum(kernel[i-j] for i in sites for j in sites)
                require(change == k*direct-eps*sum(u[i] for i in sites), "energy")
                z = [-2*eps*int(i in sites) for i in range(k)]
                want = [word[i]+z[i-1]+z[(i+1)%k]-2*z[i] for i in range(k)]
                require(signs(k, self.move(bits, p, q)) == want, "mirror interval")
                count += 1
        print(f"PASS: k={k}, {2**h} mirror words and {count} interval moves.")

    def descend(self):
        k, b, h = self.k, self.b, self.h
        # Trial initialization only. The energy test itself is independent.
        counts = [(4*j+2*b+1)**2//(16*k) for j in range(h+1)]
        bits = [0]+[2*(y-x)-1 for x, y in zip(counts, counts[1:])]
        word = signs(k, bits)
        u = self.field(word)
        steps = 0
        while True:
            minimum, p, q, _ = min(self.proposals(bits, u))
            if minimum >= 0:
                require(minimum > self.margin, "unresolved stability test")
                break
            require(minimum < -self.margin, "unresolved descent test")
            bits = self.move(bits, p, q)
            new = signs(k, bits)
            for i, (a, v) in enumerate(zip(word, new)):
                if v != a:
                    u = [x+k*(v-a)*self.g[j-i] for j, x in enumerate(u)]
            word = new
            steps += 1
        require(u == self.field(word), "field drift")
        longest = max(len(list(part)) for _, part in groupby(bits[1:]))
        gain = self.log_gain(u)
        require(gain.lo > 11*PI.hi**2/(12*k*k)+Q(1, 10**5*(longest+2)**2),
                "mirror lower bound")
        print(f"k={k}, steps={steps}, G={longest}, k log(16R)={show(k*gain, 8)}")
        return word


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int)
    args = parser.parse_args()
    constants()
    if args.size is not None:
        Mirror(args.size).descend()
    else:
        for size in (33, 35, 39):
            Mirror(size).audit()
        for size in (33, 35, 67, 75, 87, 129, 131, 257, 259, 513, 515, 1025, 1027):
            Mirror(size).descend()
