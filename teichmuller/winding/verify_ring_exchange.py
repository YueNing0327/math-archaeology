"""Certified local decoding and arbitrary balanced exchange tests.
Python 3.11+, standard library. Run beside the other ring scripts:
    python -B verify_ring_exchange.py

The mesh is fixed, not a discrete substitute for uniform Fourier control.
The analytic reductions and the precise hypotheses are in ring-exchange.md.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from verify_winding import Interval, PI, ceiling, log_bounds, require, show
from verify_ring_ceiling import N, Z, TERMS, cosine_grid, representatives

CENTER = 10_000
FILTER = (7916, 5802, 4514, 3535, 2690, 1871, 921)
GATE = (15, 11, 9, 6, 5, 3, 2)
K_MIN = 1024
P0 = Q(CENTER+2*sum(FILTER), CENTER)


def sample(j, trig, constant):
    """Interval for Z times h(j/N), including the infinite multiplier tail."""
    r2 = (N-2*j)**2
    low = 0
    for n in range(1, TERMS+1):
        p = 2*n+1
        low += (2*r2*Z)//(p*(p*p*N*N-r2))
    high = low + TERMS + ceiling(Q(Z, 8*TERMS**2))
    s = 2*j*(N-j)
    dl = N*N*Z+s*(constant[0]+low-2*Z)
    dh = N*N*Z+s*(constant[1]+high-2*Z)
    require(0 < dl <= dh, "positive denominator")
    pl, ph = CENTER*Z, CENTER*Z
    for l, b in enumerate(FILTER, 1):
        lo, hi = trig[l*j % N]
        pl += 2*b*lo
        ph += 2*b*hi
    # h=sP/D; choose endpoints also when the numerator changes sign.
    a, b = s*pl*Z, s*ph*Z
    return a//(CENTER*(dh if a >= 0 else dl)), -(-b//(CENTER*(dl if b >= 0 else dh)))


def dft():
    require(N == 4096 and isqrt(N)**2 == N and TERMS == 512, "mesh")
    lower, upper = log_bounds(4/PI.hi).lo, log_bounds(4/PI.lo).hi
    require(Q(".24") < lower <= upper < Q(".25"), "A")
    constant = (lower*Z//1, ceiling(upper*Z))
    trig = cosine_grid()
    half = [sample(j, trig, constant) for j in range(N//2+1)]
    data, eps_data = representatives(half+half[-2:0:-1])
    cosines, eps_cos = representatives(trig)
    require(all(data[j] == data[-j] and cosines[j] == cosines[-j]
                for j in range(N)), "paired sample sums")
    total = 0
    for r in range(N//2+1):
        dot = data[0]*cosines[0]+data[N//2]*cosines[r*(N//2) % N]
        dot += 2*sum(data[j]*cosines[r*j % N] for j in range(1, N//2))
        total += abs(dot)*(1 if r in (0, N//2) else 2)
    value = Q(total, N*Z*Z)
    error = Q(isqrt(N)*eps_data, Z)+Q(N*max(map(abs, data))*eps_cos, Z*Z)
    result = Interval(value-error, value+error)
    print("Mesh Fourier norm:", show(result, 12))
    return result.hi


def transfer(discrete):
    """Check smoothness bounds, alias loss, mean and finite diagonal shift."""
    b, c, r = Q(".12"), Q("3.52"), Q(".77")
    require(1-Q("1.76")/2 == b and 2*Q("1.76") == c and 4*b*c*r*r > 1,
            "D lower bound and |z|/D")
    require(4*Q("1.76")+1 < 9 and 4*Q("1.76")+2+1 < 11, "D derivatives")
    require(1/(2*b) < Q("4.17") and 4*r+9*r/(2*b) < 32 and
            4/b+72*r*r+Q("5.5")/b**2+81*r*r/b < 900, "s/D derivatives")
    for power, bound in enumerate((2, 28, 720)):
        square = int(power == 0)+2*sum(
            Q(a, CENTER)**2*(2*PI.hi*i)**(2*power)
            for i, a in enumerate(FILTER, 1))
        require(square < bound**2, ("Parseval P", power))
    require(Q("4.17")*720+2*32*28+900*2 < 6600 and 4*P0 < 26, "h smoothness")
    n = N//2-1
    root = Q(isqrt(2*10**36//(3*n**3))+1, 10**18)
    require(root**2 > Q(2, 3*n**3), "ceiling sqrt")
    loss = (Q(2*26, n)+6600*root)/(2*PI.lo**2)
    norm = Q(".604")
    require(discrete+loss < norm, "continuous Fourier norm")
    print("Aliasing loss <=", show(Interval(Q(0), loss), 12))
    require(PI.hi**2/(6-PI.hi**2/K_MIN**2) < 3, "finite diagonal correction")
    radius = log_bounds(16/PI.lo).hi + Q(6, K_MIN**2)
    require(radius < Q("1.628"), "shifted half-oscillation")
    require(norm*radius+P0/K_MIN < Q(".995"), "normalized 15-site bound")
    print("Continuous norm < 0.604; 15-site inequality < 0.995 for k>=1024.")


def local_windows():
    """Sieve by the real-space inequalities; remove every dead end."""
    allowed = set()
    for x in product((-1, 1), repeat=15):
        if any(a == b == c for a, b, c in zip(x, x[1:], x[2:])):
            continue
        total = sum(a*b for a, b in zip(x, FILTER[::-1]+(CENTER,)+FILTER))
        if abs(total) < 9950:
            allowed.add(x)
    raw = len(allowed)
    while True:
        pre, post = {s[:-1] for s in allowed}, {s[1:] for s in allowed}
        keep = {s for s in allowed if s[1:] in pre and s[:-1] in post}
        if len(keep) == len(allowed):
            break
        allowed = keep
    require((raw, len(allowed)) == (1440, 1038), "window count")
    for s in allowed:
        neighbor = sum(b*(s[7-i]+s[7+i]) for i, b in enumerate(GATE, 1))
        require(s[7]*neighbor <= -2, "gate failed")
    # Positive vector certificate for the transition matrix, not an
    # eigenvalue computed with rounded arithmetic.
    paths = {s: 1 for s in allowed}
    for j in range(80):
        last = paths
        paths = {s: sum(last.get(s[1:]+(a,), 0) for a in (-1, 1)) for s in allowed}
        if all(0 < 500*paths[s] < 741*last[s] for s in allowed):
            break
    require(all(0 < 500*paths[s] < 741*last[s] for s in allowed), "path count")
    print("15-site filter:", raw, "->", len(allowed), "windows; weights", GATE)
    print("Positive vector after", j, "steps: growth factor < 741/500")


def certificate():
    require(Q(".604")*Q("1.635")+P0/K_MIN < Q(".995"), "weak high-score bound")
    require(log_bounds(16/PI.lo).hi+Q(1, 150)+Q(6, K_MIN**2) < Q("1.635"),
            "score allowance")
    require(Q(".513")*(Q("1.635")+Q(1, 4))+Q(1, K_MIN) < 1,
            "three-letter exclusion using ring-ceiling.md (5)")
    require(28*PI.lo**2 > 256 and 6*PI.lo*(1-(3*PI.hi/11)**2/6) > 16,
            "seven-site and two-site radii")


def signed_rows():
    """Independent exact interval check of residue signs and row sums.

    All disjoint, ordered, nonempty equal-size change sets on a 9-cycle.
    One check covers every common unchanged background.
    """
    from verify_ring import costs
    k = 9
    lengths = costs(k)[2]
    count = 0
    for changes in product((-1, 0, 1), repeat=k):
        if sum(changes) or not any(changes):
            continue
        sites = [j for j, v in enumerate(changes) if v]
        indices = {j: t for t, j in enumerate(sites)}
        values = {}
        for i in sites:
            val = Interval(Q(1), Q(1))
            for j in sites:
                if i == j:
                    continue
                d = lengths[abs(i-j)]
                val = val/d if changes[i] == changes[j] else val*d
            values[i] = val
        for i in sites:
            if changes[i] != 1:
                continue
            row = Interval(Q(0), Q(0))
            plus = []
            for j in sites:
                if changes[j] == -1:
                    d = lengths[abs(i-j)]
                    v = values[i]*values[j]/(d*d)
                    if (indices[i]-indices[j]) % 2:
                        plus.append(j)
                        row += v
                    else:
                        row -= v
            require(row.lo <= 1 <= row.hi and row.hi-row.lo < Q(1, 10**25),
                    "residue identity")
            require(all((j+1) % k not in plus for j in plus), "positive spacing")
        count += 1
    print("Signed residue identity:", count, "ordered disjoint change-set pairs at k=9.")


def alternating_barrier():
    """An exchange-ball lower bound using just twelve sampled sites."""
    from math import comb
    from verify_ring import UNIT, costs, product_score
    from verify_ring_trials import split
    k = 81
    s = "0"+"01001011"*10
    require(s[::-1] not in s+s and s.count("1") == 40, "chiral example")
    sites = (20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 63)
    require("".join(s[i] for i in sites) == "01"*6, "alternating sites")
    weights, e, lengths = costs(k)
    field = {i: sum(weights[i-j] for j, c in enumerate(s) if c == "1")
             for i in sites}
    a = min(field[i] for i in sites if s[i] == "1")
    b = max(field[i] for i in sites if s[i] == "0")
    floor = Interval(Q(a-b-40*e, UNIT), Q(a-b+39*e, UNIT))
    reference = product_score(split(k, 4, 2, 1), lengths)
    require(floor.lo > reference.hi+Q(".0232"), "exchange barrier")
    volume = sum(comb(40, j)*comb(41, j) for j in range(6))
    print("k=81: distance <= 5 swaps covers", volume, "labelled words.")
    print("Alternating lower bound minus trial:", show(floor-reference, 15))


def critical_cell():
    """Check the two cell contacts by their exact distance histograms."""
    cell = "01001011"
    contacts = []
    for i, c in enumerate(cell):
        counts = [0]*4
        for j, b in enumerate(cell):
            if b == c and i != j:
                counts[min(abs(i-j), 8-abs(i-j))-1] += 1
        # d1*d2*d3=2, and d2*d3^2>2.
        require(tuple(counts) in ((1, 1, 1, 0), (0, 1, 2, 0)), "8-cell spectrum")
        if counts[0]:
            contacts.append(i)
    require(contacts == [2, 3, 6, 7] and cell[3]+cell[7] == "01", "critical sites")
    print("Critical cell:", cell, "opposite contacts at 3 and 7 mod 8.")


if __name__ == "__main__":
    transfer(dft())
    certificate()
    local_windows()
    signed_rows()
    alternating_barrier()
    critical_cell()
    print("PASS: rational checks. See ring-exchange.md for the uniform proofs.")
