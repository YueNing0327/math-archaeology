"""Directed numerical certificate for ring-ceiling.md. Python 3.11+, stdlib.

Run python -B verify_ring_ceiling.py beside verify_winding.py.
No FFT, floating point, PDE solution, or enumeration of optimal words.
This script certifies the fixed mesh estimate; the proof in the note
controls the entire Fourier tail, sampling on any odd ring, and the geometry.
"""
from fractions import Fraction as Q
from math import isqrt
from verify_winding import PI, ceiling, log_bounds, require, Interval, show

N = 4096
Z = 10**18
TERMS = 512


def cosine(j):
    """Integer bounds for Z*cos(2*pi*j/N) in the first quadrant."""
    require(0 <= j <= N//4, "first quadrant")
    x = 2*j*PI/N
    xl, xu = (x.lo*Z)//1, ceiling(x.hi*Z)
    require(0 <= xl <= xu <= 2*Z, "reduced argument")
    lo = hi = a = b = Z
    for n in range(1, 17):
        divisor = Z*Z*(2*n)*(2*n-1)
        a = a*xl*xl//divisor
        b = -(-b*xu*xu//divisor)
        if n % 2:
            lo -= b
            hi -= a
        else:
            if n < 16:
                lo += a
            hi += b
    # The alternating terms decrease from n=1 onward.
    # Degree 30 is a lower bound; degree 32 an upper bound.
    return max(0, lo), min(Z, hi)


def cosine_grid():
    first = [cosine(j) for j in range(N//4+1)]
    half = first + [(-hi, -lo) for lo, hi in reversed(first[:-1])]
    return half + half[-2:0:-1]


def sample(j, trig, constant):
    """Enclose Z*h(j/N); denominators below are scaled by N^2 Z."""
    r2 = (N-2*j)**2
    lower = 0
    for n in range(1, TERMS+1):
        p = 2*n+1
        lower += (2*r2*Z)//(p*(p*p*N*N-r2))
    upper = lower + TERMS + ceiling(Q(Z, 8*TERMS**2))
    s = 2*j*(N-j)
    den_lo = N*N*Z+s*(constant[0]+lower-2*Z)
    den_hi = N*N*Z+s*(constant[1]+upper-2*Z)
    require(0 < den_lo <= den_hi, "positive sample denominator")
    num_lo = s*(20*Z+19*trig[0])*Z
    num_hi = s*(20*Z+19*trig[1])*Z
    return num_lo//(39*den_hi), -(-num_hi//(39*den_lo))


def representatives(pairs):
    values, err = [], 0
    for lo, hi in pairs:
        require(lo <= hi, "interval ordering")
        mid = (lo+hi)//2
        values.append(mid)
        err = max(err, mid-lo, hi-mid)
    return values, err


def dft_bound():
    require(N == 4096 and isqrt(N)**2 == N, "fixed grid")
    low = Q(1, 4)+log_bounds(4/PI.hi).lo
    high = Q(1, 4)+log_bounds(4/PI.lo).hi
    require(Q(2, 5) < low <= high < 1, "diagonal shift")
    constant = ((low*Z)//1, ceiling(high*Z))
    trig = cosine_grid()
    require(len(trig) == N, "cosine grid length")
    half = [sample(j, trig[j], constant) for j in range(N//2+1)]
    data, eps_data = representatives(half+half[-2:0:-1])
    cosines, eps_cos = representatives(trig)
    require(all(data[j] == data[-j] and cosines[j] == cosines[-j]
                for j in range(N)), "real even data")
    # Even data and even cosine: both the input sum and output sum pair off.
    total = 0
    for r in range(N//2+1):
        value = (data[0]*cosines[0] + data[N//2]*cosines[r*(N//2) % N]
                 + 2*sum(data[j]*cosines[r*j % N] for j in range(1, N//2)))
        total += abs(value) * (1 if r in (0, N//2) else 2)
    central = Q(total, N*Z**2)
    # DFT normalized by 1/N. Parseval controls the sample perturbation
    # before replacing cosines. Cosine errors use the exact midpoints.
    error = Q(isqrt(N)*eps_data, Z) + Q(N*max(map(abs, data))*eps_cos, Z**2)
    result = Interval(central-error, central+error)
    require(result.hi < Q(512, 1000), "sample Fourier norm")
    print("N =", N, "finite DFT norm", show(result, 12))
    return result


def transfer():
    # Bounds for |(sP)''| and |(sP)'| use |P'|<=4, |P''|<=20.
    require(2*PI.hi*19/39 < 4 and 4*PI.hi**2*19/39 < 20, "filter")
    require(2*Q(8, 5)+Q(1, 4) < 4 and
            4*Q(8, 5)+4*Q(1, 2)+1 < 10, "denominator derivatives")
    # D >= b + c*z^2, z=1/2-x. Use |D'|<=8|z|, sP<=8D/5,
    # |z|/D<=5/8 (AM-GM) and z^2/D<=5/16 in the quotient rule.
    b, c = Q(1, 5), Q(16, 5)
    require(1-Q(8, 5)/2 == b and 2*Q(8, 5) == c and
            4*Q(8, 5)+1 < 8, "central denominator")
    require(19*PI.hi**2/39 < 5 and Q(1, 78) <= Q(8, 5)*b and
            5 <= Q(8, 5)*c, "central numerator")
    require(4*b*c*Q(5, 8)**2 >= 1 and c*Q(5, 16) >= 1, "central ratios")
    curvature = (30+2*4*8*Q(5, 8)+Q(8, 5)*10+2*Q(8, 5)*64*Q(5, 16))/b
    require(curvature == 750, "curvature")
    # sqrt(2N+1)/sqrt(N) and sqrt(2) are both < 3/2.
    interpolation = (Q(3, 16)+Q(3, 8)/PI.lo)*curvature/(N*isqrt(N))
    require(interpolation < Q(1, 1000), "continuous interpolation tail")
    print("continuous interpolation error below", show(Interval(0, interpolation), 12))
    require(PI.hi**2/(6-PI.hi**2/9) < 3 and Q(3)*25/4 < 19,
            "finite diagonal shift and norm transfer")
    # Reference: strong rounding bound through 31, seam formulas through
    # 509, then the unrestricted tail. No enumeration of the k0 sites.
    k0 = 2**18
    first, second = 15, 254
    a, last = 2*first+1, 2*second+1
    require(5*first**4+first**2 < k0 and a == 31, "rounded second difference")
    require(4*((second+1)**2+2*(second+1)) < k0 and last == 509
            and 4*second+1 == 1017 and last < k0//2, "extended seam")
    require(2+2+Q(8, 3) == Q(20, 3), "far-tail coefficient")
    eta = (Q(2, k0-1)+Q(3*a, k0)+(2+Q(4*second+1, k0))/a
           + Q(8, 3*last)+Q(1, 100*k0**2))
    require(eta < Q(".0703") and log_bounds(16/PI.lo).hi < Q("1.628"),
            "reference oscillation")
    require(Q(".512")+interpolation < Q(".513"), "all-frequency bound")
    lhs = (Q(".513")+Q(19, k0))*(Q("1.628")+Q(".0703")+Q(1, 4))
    require(lhs < 1-Q(1, k0), "triple excluded")
    print("Reference remainder below", show(Interval(0, eta), 12))
    print("Three-site bound below", show(Interval(0, lhs), 12))
    print("PASS: analytic transfer constants; no 000 or 111 for odd k >= 2^18.")


if __name__ == "__main__":
    dft_bound()
    transfer()
