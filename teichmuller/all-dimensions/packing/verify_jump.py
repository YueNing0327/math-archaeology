"""Interval checks for the forward jump test in jump.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from verify_thin_ring import fee_lower, interval, power, require, SCALE

JUMP = Q(1,400)
BORDER = Q('.60')
STRONG = Q('.81')
lower = lru_cache(maxsize=None)(fee_lower)


def constants():
    require(Q('1.22')*JUMP<Q('.06')**2, 'chord without self')
    require(STRONG*lower(Q('.06'))>Q('.883')*SCALE, 'strong row')
    require(4*Q('.883')*(Q('1.001')-STRONG)>Q('.765')**2, 'adjacent threshold')
    require(power(interval(2),1/interval('.85')).hi < interval('2.27').lo, 'dual')
    require(power(interval(2),1/interval('.85')-1).hi < interval('1.14').lo, 'slope')
    require(power(interval('7.70'),1/interval('8.411')).lo*Q('1.80')>Q('2.27')*SCALE,
            'chord constant')
    require(Q('.894')*Q('1.14')*Q('1.8')*JUMP/(Q('.85')*Q('.36'))<Q('.015'), 'dual cost')
    require((Q('1.001')-BORDER)/Q('.641')>Q('.625'), 'transition beta')
    require((Q('1.001')-BORDER)/Q('.883')>Q('.45'), 'opposite beta')
    require(Q('.80')*Q('.625')>=Q('.5'), 'tangent')


def normal_discount():
    require(power(interval('7.7'),1/interval('8.411')).lo > interval('1.27').hi, 'share')
    def gain(x):
        if x == 0:
            return 0
        return (power(interval(x),1/interval('.85'))*Q('1.27')).lo
    require(gain(Q('.13')) > interval('.11').hi, 'large share')
    for j in range(100):
        left,right=Q(j,300),Q(j+1,300)
        require(lower(right)>Q('1.10')*(SCALE-gain(left)), 'credit factor')
    require(Q('1.10')*STRONG>Q('.883'), 'normal strong')


def run(medium,refine):
    slab = (Q('.36'),BORDER) if medium else (BORDER,STRONG)
    stack=[(*slab,Q(0),Q(1),refine,0)]
    count=depth=0
    least=SCALE
    while stack:
        a,b,l,h,k,dep=stack.pop()
        d=a/(1-Q('.88')*l)
        r=min(1-Q('.74')*l*l,2*h/(Q('.85')*d))
        third=Q(1,3)
        if medium:
            beta=(Q('1.001')-a)/Q('.641')
            m=max(beta*max(Q('.8'),r)+Q('.015'), third+r*(beta-third))
            need=Q('.882')*(b-Q('.36'))/Q('.641')
            margin = d*lower(m)-need*SCALE if m<1 else -1
        else:
            beta=(Q('1.001')-a)/Q('.883')
            need=b-Q('.118')
            base=third+r*max(0,beta-third)
            m=max(beta*r+Q('.06'),min(base,beta*r+Q('.13')))
            margin=min(d*lower(m),max(d,a/Q('.89'))*lower(base))-need*SCALE
        ok=margin>0
        if ok and not k:
            count+=1
            depth=max(depth,dep)
            least=min(least,margin)
            continue
        if dep>54:
            raise ArithmeticError((a,b,l,h,d,r,m,need))
        k-=int(ok)
        if 2*(b-a)>h-l:
            mid=(a+b)/2
            stack.extend(((a,mid,l,h,k,dep+1),(mid,b,l,h,k,dep+1)))
        else:
            mid=(l+h)/2
            stack.extend(((a,b,l,mid,k,dep+1),(a,b,mid,h,k,dep+1)))
    print('medium' if medium else 'upper',count,'closed boxes, max depth',depth,
          'margin >=',str(least*10**10//SCALE)+'/10000000000',flush=True)


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--refine',choices=(0,1,2),type=int,default=0)
    refine=parser.parse_args().refine
    constants()
    normal_discount()
    for mode in (True,False):
        run(mode,refine)
    print('PASS: jump/forward <= 1/400 or jump <= normal return')
