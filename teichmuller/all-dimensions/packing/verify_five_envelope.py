"""Directed integral constants and analytic tails for five-envelope.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import SCALE, I, interval, power, require

LO, HI = Q('9.410'), Q('9.411')
P = I(interval(LO).lo,interval(HI).hi)
G = 1-1/P


def t_power(t):
    if t <= Q(1,512):
        return I(0,interval(t**9).hi)
    return power(interval(t),P)


def integrate(refine):
    n=4096 * 2**refine
    d=e=interval(0)
    last=t_power(Q(0))
    for j in range(n):
        a,b=Q(j,n),Q(j+1,n)
        right=t_power(b)
        u=I(last.lo,right.hi)
        last=right
        if a<=Q(1,512):
            r=I(0,interval(b**6).hi)
            s=I(0,interval(b**7).hi)
        else:
            x=I(interval(a).lo,interval(b).hi)
            r,s=u/(x*x*x),u/(x*x)
        d+=(1+r)*power(1+u,-G)
        e+=(1+s)/(1+u)
    d,e=d/n,e/n
    require(d.lo>interval('1.041').hi and d.hi<interval('1.061').lo,'D')
    require(e.lo>interval('1.018').hi and e.hi<interval('1.028').lo,'E')
    print('Reflected integrals:',n,'panels each')
    for label,z in [('D',d),('E',e)]:
        print(label, z.lo*10**7//SCALE, -(-z.hi*10**7//SCALE),'in units of 1e-7')
    n//=8
    g=sq=interval(0)
    for j in range(1,n+1):
        g+=power(1+t_power(Q(100*j,53*n)),-G)
        sq+=(2*j-1)*power(1+interval('1.10')*t_power(Q(20*j,13*n)),-G)
    g=g*100/(53*n)
    sq=sq*200/(169*n**2)
    require(g.lo>interval('1.03').hi,'gain')
    require(sq.lo>interval('.53').hi,'square')
    print('Self and square:',n,'panels each, lower sums x 1e7:',
          g.lo*10**7//SCALE,sq.lo*10**7//SCALE)


def constants():
    a,b=Q('.873'),Q('.894')
    require(a<1-1/LO<1-1/HI<b and Q(143,128)<1/b,'dual exponent')
    require(Q(121,131)>Q('1.032')*b,'triangle')
    require(Q('.52')<Q('1.041')/2<Q('1.061')/2<Q('.531'),'half moments')
    require(b/(LO-2)<Q('.152') and b/(LO-2)/(LO+1)<Q('.0171'),'forward tail')
    require(1/((HI-2)*(HI+1))-b/((2*LO-2)*(2*LO+1))>Q('.009'),'jump tail')
    require(1/(LO**2-1)<Q('.0163') and 1/(LO+1)<Q('.10'),'share')
    require(Q('.52')-Q('.531')/3>Q('.342'),'slab correction')
    h=Q('.53')
    coeff=Q('1.03')-Q('.79')*a*Q('.531')
    require(0<2*coeff*h<1 and coeff*h*h-h+Q('.79')*a/2>0,'strong input')
    require(Q('.118')<1/Q('8.411'),'minor angle')
    require((Q(1)/Q('.85')-Q('.118')/Q('.883'))**2 <
            4*(Q('1.001')-Q('.79'))/(Q('.883')*Q('.85')),'collision bound')
    require((Q('.61')-Q('.118'))/Q('.85')<Q('.60')<Q('.391')/Q('.641'),
            'share at a collision')
    require(Q('.85')*Q('.60')>Q('.242'),'neighbor compensation')
    require(Q('.85')<Q('.86') and 1-Q('.118')/Q('.79')<Q('.86') and
            Q('.882')*(Q('.61')-Q('.36'))/Q('.641')/Q('.61')<Q('.86') and
            Q('.883')/Q('.79')<Q('1.12'),'demand ratios')
    def check_m(x,y,m):
        x,y=sorted(map(Q,(x,y)),reverse=True)
        return Q(m)>x and (Q(m)-x)**2> x*x + Q('2.92')*y*y
    require(Q('1.061')/24<Q('.045') and
            Q('.883')*Q('.045')/(Q('.032')*8)<Q('.156') and
            check_m('.045','.156','.34') and Q('1.12')*Q('.514')/8<1-Q('.34'),
            'large jump')
    require(Q('.0001')/a/Q('.36')<Q('.00032') and
            Q('.86')*Q('.0001')/a/Q('.032')/Q('.1')<Q('.041') and
            Q('1.061')/30<Q('.041') and check_m('.00032','.041','.09') and
            Q('.86')<1-Q('.09'),'small self')
    print('PASS: analytic constants and both tails')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--refine',type=int,choices=(0,1,2),default=0)
    constants()
    integrate(parser.parse_args().refine)
