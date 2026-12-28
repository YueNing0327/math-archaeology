"""Finite exact checks for ring-corridor.md. Python 3.11+, standard library.

The proof of the growth barrier is analytic; this script only checks identities
and the comparisons of exponents used there. No asymptotic sampling.
"""
from fractions import Fraction as Q
from itertools import combinations

from verify_winding import require


def exponents():
    gamma = Q(1, 128)
    p = Q(3, 2)
    lower, upper = p-gamma, p+gamma
    require(1 < lower < p < upper < 2, "single-sided powers")
    require(p*(p-1) > upper*(upper-1)/4, "convexity up to outer boundary")
    # Integral of the numerator alone; 1/(1-t) increases its magnitude.
    def first_term(power):
        return power*(1/(power-1)-1/(2-power))

    require(first_term(lower) > Q(1, 20) and first_term(p) == 0
            and first_term(upper) < -Q(1, 20), "principal value signs")
    rho = 2*gamma/3
    eta = Q(1, 20)
    separation = (1-rho)/2
    savings = {
        "paired truncation": 1-eta,
        "crossed short arms": eta,
        "mesh": separation-2*eta,
        "principal value holes": eta*(lower-1),
        "short resonance tail": Q(1, 8),
        "resonance thickness": Q(3, 4),
    }
    require(min(savings.values()) > rho, "all savings dominate rho")
    require(4*(Q(1, 2)-gamma) > 1 and 2-upper > gamma,
            "outer cutoff errors")
    print("PASS: barrier, principal value signs, power savings",
          ", ".join(f"{key}={value}" for key, value in savings.items()))


def lift(signs):
    """Build the even lift on Z by its recurrence, not a periodic inverse."""
    k = len(signs)
    period = 2*k
    vals = [0, 0]
    for j in range(1, 2*period):
        vals.append(2*vals[-1]-vals[-2]+signs[j % k]-(-1)**j)
    # Along each residue the first difference across 2k grows by 4k.
    def value(n):
        q, j = divmod(n, period)
        return vals[j]+q*(vals[j+period]-vals[j])+period*q*(q-1)

    minima = []
    for j in range(period):
        slope = vals[j+period]-vals[j]
        # Last minimizer uses the first strictly positive forward difference.
        q = (-slope)//(2*period)+1
        t = j+period*q
        v = value(t)
        require(value(t-period) >= v < value(t+period), "quadratic minimum")
        minima.append((v, -t))
    minimum, negative_root = min(minima)
    root = -negative_root
    word = {j: value(root+j)-minimum for j in range(-k, 2*k+4)}
    tau = 1 if root % 2 == 0 else -1
    require(tau == -1 and [word[j] for j in (-2, -1, 0, 1)] == [0, 0, 0, 2],
            "last zero and its neighbors")
    for j in range(1-k, 2*k+3):
        require(word[j] % 2 == 0 and word[j] >= (2 if j > 0 else 0),
                "integer lift and positivity")
        difference = word[j-1]+word[j+1]-2*word[j]
        require(difference == signs[(root+j) % k]-(tau if j % 2 == 0 else -tau),
                "lift second difference")
    return word


def record_pairs(signs):
    e = lift(signs)
    k = len(signs)
    tested = moved = 0
    # Finite supports P(t)=3t/4 and mu P(t)=11t/16, t>=0.
    # These are tests of the contact algebra, not the asymptotic power wall.
    for r in range(1, k):
        if 4*e[r]-3*r < max(4*e[t]-3*t for t in range(r+3)):
            continue
        y = min(range(r+1), key=lambda t: (16*e[t]-11*t, -t))
        high, low = e[r], e[y]
        require(y < r and (r % 2, y % 2) == (1, 0), "record signs")
        require([e[j] for j in range(r-1, r+3)] == [high-2, high, high, high],
                "upper step")
        require([e[j] for j in range(y-2, y+2)] == [low, low, low, low+2],
                "lower step")
        require(high-low <= (r-y)*(r-y+1), "distance to lower record")
        tested += 1
        moved += y > 0
    return tested, moved


def finite_words():
    count = records = moved = 0
    for k in range(3, 14, 2):
        for subset in combinations(range(k), k//2):
            signs = [-1 if i in subset else 1 for i in range(k)]
            tested, nonzero = record_pairs(signs)
            count += 1
            records += tested
            moved += nonzero
    require(moved > 0, "tests include moved lower records")
    print(f"PASS: {count} labeled odd rings, {records} contact pairs "
          f"including {moved} with y>0.")


def weight(length):
    """exp(f_length), rational also for the two omitted weights."""
    return Q(1) if length <= 1 else Q(length**2, length**2-1)


def step_difference(r, start):
    """exp of the potential difference for the step 2 * 1[t>=start]."""
    x, z = r+1, -1
    require(z < start <= x, "test step separates the two peaks")
    ans = Q(1)
    for first in (max(2, x-start+1), max(2, start-z)):
        ans *= Q(first, first-1)**2
    return ans


def kernels():
    count = 0
    for r in range(1, 257):
        x, z = r+1, -1
        for t in range(-r-5, 2*r+6):
            if min(abs(t-z), abs(t-x)) < 2:
                continue
            left = weight(abs(t-z))
            right = weight(abs(t-x))
            require((left > right) == (2*t < r) and
                    (left < right) == (2*t > r), "single kernel sign change")
            count += 1
        two = step_difference(r, 1)*step_difference(r, r)
        require(two == 16*Q(r+1, r)**4, "two exact steps")
        require(step_difference(r, r//2+1) >= 1, "central step")
    require(step_difference(1, 1) == 16, "isolated step")
    print(f"PASS: {count} coefficient signs and 256 exact step differences.")


def resonances():
    tested = endpoints = 0
    for r in (1024, 4096, 16384):
        for den in range(14, 111):
            # s=1/den; the common numerator grid includes exact collisions.
            for distance in range(2, r//8+1):
                center = 2*r*distance
                modulus = 4*r*den
                for extra in (0, (distance+1)**2):
                    margin = 2*r+extra
                    if 2*margin >= modulus:
                        continue
                    n = (center+margin)//modulus
                    reflected = (-center+margin)//modulus
                    is_bad = abs(center-n*modulus) <= margin
                    require(n+reflected == (-1 if not is_bad else 0),
                            "reflected upper floors")
                    # Reflected lower ceilings are the negatives of the floors.
                    if is_bad:
                        require(n >= 1 and 2*distance >= 2*den*n,
                                "nonzero even integer and distance")
                        endpoints += abs(center-n*modulus) == margin
                    tested += 1
    require(endpoints > 0, "endpoints covered")
    print(f"PASS: {tested} reflected rounding pairs including "
          f"{endpoints} endpoint collisions.")


if __name__ == "__main__":
    exponents()
    finite_words()
    kernels()
    resonances()
