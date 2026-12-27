"""Directed estimates for thin-ring.md; all comparisons are rational."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import interval, power, require, SCALE

G = interval('.894')
EPS = Q('.001')


def fee_lower(m):
    return (2*power(1-power(interval((1+m)/2),1/G),G)).lo


def height(d,u):
    return Q('.85')*d / (2*(1+EPS+Q('.85')*(d-u)))


def lower_pair(u):
    d = u
    for _ in range(3):
        d = u/(1-Q('.88')*height(d,u))
    return d,height(d,u)


def constants():
    require(Q('.85') < 1-1/Q('6.70') < 1-1/Q('9.411') < Q('.894'), 'p range')
    require(1-Q('.894')/Q('7.70')>Q('.88') and 1-2/Q('7.70')>Q('.74'), 'powers')
    require(1+1/Q('4.70')<Q('1.22'), 'side input')
    require((Q('.06')-EPS)**2>2*Q('1.22')*EPS, 'two omitted edges')
    require(fee_lower(Q('.06'))>SCALE, 'weak credit')
    d,h = lower_pair(Q('.60'))
    require(d>Q('.8') and h<Q('.30'), 'three substitutions')
    require(power(interval(Q('10.411')*EPS/(Q('.85')*Q('.8'))),interval('.85')).hi
            < interval('.04').lo, 'strong residual')
    require(fee_lower(Q('.04'))*Q('.8')>Q('.883')*SCALE, 'strong credit')
    require((1-Q('.74')*Q('.30')**2)*Q('.625')>Q('.5'), 'dual base')
    require(Q('.894')*Q('2.27')*Q('1.14')*EPS/(Q('.85')*Q('.36')) < Q('.009'),
            'dual tangent')
    require(power(interval(2),1/interval('.85')).hi < interval('2.27').lo and
            power(interval(2),1/interval('.85')-1).hi < interval('1.14').lo,
            'dual powers')
    require(Q('.118')*Q('8.411')<1, 'minor weight')
    require(Q('.482')+Q('.364')<Q('.883') and Q('.24')/Q('.641')<Q('.375'), 'mixing')
    require((1+4*Q('.0001'))/(1-5*Q('.0001')) <= 1+EPS, 'background')


def middle(refine):
    # Monotone lower substitutions for d,h and decreasing beta.
    step = Q('.001')/(2**refine)
    least = SCALE
    for j in range(240*(2**refine)):
        l = Q('.36')+step*j
        r = l+step
        d,h = lower_pair(l)
        high_beta = (Q('1.001')-l)/Q('.641')
        low_beta = (Q('1.001')-r)/Q('.641')
        m = (1-Q('.74')*h*h)*high_beta+Q('.010')
        require(m<1, ('wall coefficient',l,r))
        bound = d*fee_lower(m) - Q('.882')*SCALE*(1-low_beta)
        require(bound>0, ('gap',l,r))
        least = min(least,bound)
    print('Medium transition:',240*(2**refine),'closed intervals; credit margin >=',
          str(least*10**9//SCALE) + '/1000000000')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--refine', type=int, choices=(0,1,2), default=0)
    constants()
    middle(parser.parse_args().refine)
    print('PASS: all diagonal prices, Q/U <= 1.001')
