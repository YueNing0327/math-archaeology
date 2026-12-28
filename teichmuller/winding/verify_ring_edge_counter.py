"""Exact finite checks for ring-edge-counter.md; no Airy tables required."""
from fractions import Fraction as Q
from itertools import product

from verify_ring_airy import cubert, fundamental, slope
from verify_winding import Interval, PI, require, show


def four_sites(p, q):
    return (4*(1-1/(p*p)) + 1/(p*q)
            + (p-1)/(p*(1+p)) + (1+p)/(q*(p+q)*(1+p+q)))


def airy_check():
    # The recessive solution normalized to +1 at the origin, as in
    # verify_ring_airy.py. For t>=0 this solves f''+tf=0.
    s = slope()

    def value(t):
        return fundamental(-t, 0) + s*fundamental(-t, 1)

    roots = []
    last = Q(0)
    for index, (a, b) in enumerate([
            ("2.33810741045", "2.33810741047"),
            ("4.08794944412", "4.08794944414"),
            ("5.52055982808", "5.52055982811"),
            ("6.78670809006", "6.78670809009")]):
        a, b = Q(a), Q(b)
        sign = (-1)**index
        require((value(a)*sign).lo > 0 and (value(b)*sign).hi < 0, "root signs")
        # The elementary two-zero separation pi/sqrt(b) excludes three
        # roots in (last,b). Opposite signs at the ends imply one root.
        require(last < a < b and (b-last)**2*b < 4*PI.lo**2, "root count")
        roots.append(Interval(a, b))
        last = b
    d, e, f = [v-u for u, v in zip(roots, roots[1:])]
    p, q = e/d, f/d
    p_lo, p_hi, q_lo, q_hi = [Q(i, 100) for i in (81, 83, 71, 73)]
    require(p_lo < p.lo < p.hi < p_hi and q_lo < q.lo < q.hi < q_hi, "ratios")
    lower = (4*(1-1/p_lo**2) + 1/(p_hi*q_hi)
             + (p_lo-1)/(p_lo*(1+p_lo))
             + (1+p_lo)/(q_hi*(p_hi+q_hi)*(1+p_hi+q_hi)))
    require(lower > Q(45, 1000), "four-site obstruction")
    normalized = d/cubert((3*PI/2)*(3*PI/2))
    require(Q(".6225459") < normalized.lo < normalized.hi < Q(".6225461"), "gap")
    require(Q(1, 2) < Q(4, 5)**3, "chain gap ratio")
    print("PASS: first 4 roots, p", show(p, 9), "q", show(q, 9))
    print("H >= %.10f on the rectangle; Airy gap" % float(lower),
          show(normalized, 9))


def force_check():
    count = 0
    for n in range(4, 8):
        for gaps in product((1, 2, 3), repeat=n-1):
            x = [0]
            for g in gaps:
                x.append(x[-1]+g)
            d = Q(gaps[0])
            p, q = gaps[1]/d, gaps[2]/d
            u = [v/d for v in x]
            grad = [n*x[i]-sum(x)-sum(Q(1+(abs(i-j) == 1), x[i]-x[j])
                    for j in range(n) if i != j) for i in range(3)]
            scaled = [d*d*(grad[i+1]-grad[i])/gaps[i] for i in range(2)]
            rhs = [4-1/p, 4/p**2-1/p-1/(p*q)]
            tail = []
            for i in range(2):
                terms = {j: 1/((u[j]-u[i])*(u[j]-u[i+1]))
                         for j in range(n) if j not in (i, i+1)}
                require(scaled[i] == n*d*d+sum(terms.values())-rhs[i], "force")
                tail.append(sum(v for j, v in terms.items() if j >= 4))
            require(tail[0] <= tail[1], "ordered tails")
            require(four_sites(p, q) == tail[0]-tail[1]-scaled[0]+scaled[1],
                    "four sites")
            count += 1
    print("PASS:", count, "force differences, tails and four-site identities")


def chain_check():
    count = ties = 0
    for n in list(range(1, 129))+[288, 800, 1800]:
        optima = []
        for j in range(1, n+1):
            def cost(d):
                return j*d+Q(n, 2*d*d)
            d = 1
            while cost(d+1) < cost(d):
                d += 1
            tied = cost(d+1) == cost(d)
            optima.append((d, d+int(tied)))
            require(j*(d-1)**3 < n < j*(d+1)**3, "nearest integer")
            ties += int(tied)
            count += 1
        for choice in (0, 1):
            gaps = [pair[choice] for pair in optima]
            # Include even the first unused layer; beyond it the active
            # ranks are empty and the remaining b_l telescope exactly.
            end = max(gaps)
            loss = Q(n, 2*(end+1)**2)
            for length in range(1, end+1):
                threshold = Q(n, 2)*(Q(1, length**2)-Q(1, (length+1)**2))
                expected, rem = divmod(threshold, 1)
                if rem == 0 and not choice:
                    expected -= 1
                require(sum(d > length for d in gaps) == expected, "layer")
                loss += threshold-expected
            require(loss == Q(3*n, 2)-sum(gaps), "layer sum")
    require(ties > 0, "missing integer ties")
    print("PASS:", count, "integer gap optima;", ties, "ties; both layer sums")


if __name__ == "__main__":
    airy_check()
    force_check()
    chain_check()
