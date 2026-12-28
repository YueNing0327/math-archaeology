"""Close the necessary condition for a nine-site maximizing probability."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import require
from residual_price import ETA, LIMIT


def check():
    left, right = Q(2), Q(2245, 1000)
    A = 1/Q(47, 100)**2+10**6*LIMIT
    R, tau = Q(2053, 1000), Q(431, 1000)
    require(ETA == Q(6, 1000) and 10**6*LIMIT == Q(195, 1000))
    require(0 < left < right < min(1/ETA, A-1))
    coefficient = (1+ETA*(1-A))/(1+ETA)
    require(coefficient > 0)
    gap = coefficient*tau**2-(2*right+1-A)/right**2
    require(gap > Q(28, 1000))

    delta = 2*left+1-ETA*left**2-A
    low = delta*(R**2-1/left**2)
    require(delta > 0 and low > Q(10073, 10000) > 1+ETA)
    print('Coefficient lower bound, floor x1e9:', gap*10**9//1)
    print('Right side lower bound, floor x1e9:', low*10**9//1)
    print('Contradiction margin, floor x1e9:', (low-1-ETA)*10**9//1)
    print('Nine-site maximizing z excluded (scaled):', left, 'to', right)


if __name__ == '__main__':
    check()
