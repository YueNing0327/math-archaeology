"""Directed density interval for ring-band.md; standard library only."""
from fractions import Fraction as Q

from verify_ring import chord
from verify_winding import Interval, PI, ceiling, log_bounds, require, show


def two_modes():
    c = sum(2/(2*n+Q(1, 2))**2 for n in range(1, 101))
    require(c > Q(593, 1000) > 6*PI.hi**3/315, "small arc")
    require(c/36 > PI.hi/315*Q(9, 8), "middle arc")
    require(c*(Q(1, 4)-Q(2, 315))**2 > 2*PI.hi/315, "end arc")
    require(2*PI.hi/315 < 2*log_bounds(Q(4, 3)).lo and
            6*PI.hi/315 < 1, "even saving and positive derivative")
    require(Q(1, 4)-Q(2, 315)/PI.hi < Q(248, 1000), "lower endpoint")
    print("PASS: two-mode pressure and density < 0.248")


def slit_endpoint(mesh=32768):
    require(mesh % 4 == 0, "quarter periods")
    half = mesh//2
    unit = 10**15
    r = Q(14, 25)
    rho = 4*r/(1+r)**2
    c = -log_bounds(rho)
    sine = [Interval(Q(0), Q(0))]+[chord(mesh, j)/2 for j in range(1, half+1)]

    def phase(j):
        t = sine[min(2*j, mesh-2*j)]
        x = (-2)*sine[j]*sine[j]+1
        alpha = c*t*(2*x-4)/(6*PI)+Q(j, mesh)
        return (unit*alpha.lo)//1, ceiling(unit*alpha.hi)

    cursor = bound = 0
    prev_lo, prev_hi = phase(0)
    for i in range(1, half+1):
        target = rho*sine[i].hi**2
        while sine[cursor].lo**2 < target:
            cursor += 1
        lo, hi = phase(i)
        require(lo > prev_hi and cursor <= i, "monotone phase or x grid")
        bound += cursor*(hi-prev_lo)
        prev_lo, prev_hi = lo, hi
    lower = Q(1, 2)-2*Q(bound, mesh*unit)
    require(lower > Q(260958, 1000000), "slit endpoint")
    print("PASS: slit density above", show(Interval(lower, lower), 10))


if __name__ == "__main__":
    two_modes()
    slit_endpoint()
