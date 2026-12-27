"""Continuum certificates for adjacent.md, using directed logs / integer roots."""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_rise import chi_lo, neglog_lo, neglog_hi, omega, point_tangent, sqrt_down
from verify_cone import check_tangents
from ramp_constants import exp_point, interval, SCALE

A = Q('.36')
B = Q('.73')
T = B/25
PAY = Q('.6')
CUT = Q(25,64)
END = Q('.85')


def constants():
    check_tangents()   # F(v) <= 4+.07v
    v = Q('.7')
    z = 1/(1+v)
    f_hi = Q(17,19)*(neglog_hi(z)+sum((1-z**j)/j for j in range(1,9))+(1-z**8)/16)
    slope = Q(17,19)*((1-z**9)/v+z**9/2)
    assert f_hi-slope*v < Q('1.30') and slope < Q('1.28')
    assert exp_point(interval(A*Q('1.28')).hi).hi < interval(2-A*Q('1.02')).lo
    assert A*(4+Q('.07')*3)<2-A and A*Q('.07')<Q('.026')
    assert neglog_lo(Q(1,3))-Q(2,3)-Q('.026') > Q('.193')
    assert 2-2*Q('1.6')+Q('1.6')*neglog_hi(CUT)<Q('.31')
    assert END*neglog_lo(END)/(1-END) > Q('.59')+A*Q('.895')
    assert A*Q('.895')/END < Q('.4')
    assert Q('.4')*(chi_lo(Q(1,64))-2)>A*9
    assert neglog_lo(Q(1,64))-A*9>Q('.31')
    for r in (T,Q('.7')):
        assert PAY*r*neglog_lo(r) > Q('.05')
    assert PAY*T*neglog_lo(T/B)>Q('.05') and Q('.7')*Q('.075')>Q('.05')
    assert Q('.325')*Q('.59') < 4*Q('.05')
    assert PAY*neglog_lo(Q('.36')/B)>Q('.4') and PAY*neglog_lo(T/B)>1
    assert Q('.001')*675 < PAY*neglog_lo(T/B)
    assert Q('.9991')*Q('1.001')>1 and Q('.9991')*A>Q('.355')
    assert Q('.30')/(1-1/Q('6.7')) < Q('.355')
    assert Q('.0009')*Q('1.001')>Q('.0009')
    assert Q('.01')**2/(1-1/Q('6.7')) < Q('.0009')


def donation(lo,hi):
    # h(theta) decreases. Use its upper bound at lo.
    fee = A*(1-lo)*omega(lo)/lo
    if fee > Q('.4')*(chi_lo(hi)-2)/Q('.855'):
        return False
    assert Q('.855')**2 > B
    if hi<=CUT:
        return neglog_lo(hi)-fee >= Q('.31')
    assert lo>=CUT
    return (neglog_lo(hi)-fee >= Q('.075') and
            chi_lo(hi)-2-fee >= PAY*neglog_hi(lo))


def check_donation(refine):
    stack=[(Q(1,64),CUT,refine),(CUT,END,refine)]
    passed=0
    while stack:
        lo,hi,k=stack.pop()
        ok=donation(lo,hi)
        if ok and not k:
            passed+=1
            continue
        k-=int(ok)
        assert hi-lo>Q(1,10**9)
        mid=(lo+hi)/2
        stack.extend([(lo,mid,k),(mid,hi,k)])
    return passed


def late_price(a):
    u = min(B,max(T,PAY*a))
    return u-T+PAY*a*neglog_lo(u/B)


def check_late(refine):
    # v<=.001 handled analytically as in rise-next section 7.
    stack=[(B,Q(1),Q('.001'),Q(1),0,refine)]
    count=depth=0
    while stack:
        l,h,a,b,d,k=stack.pop()
        ok=point_tangent(a,omega(b),chi_lo(h)) <= l+late_price(a)
        if ok and not k:
            count+=1
            depth=max(depth,d)
            continue
        if d>55:
            raise ArithmeticError((l,h,a,b))
        k-=int(ok)
        if h-l>2*(b-a):
            m=(l+h)/2
            stack.extend([(l,m,a,b,d+1,k),(m,h,a,b,d+1,k)])
        else:
            m=(a+b)/2
            stack.extend([(l,h,a,m,d+1,k),(l,h,m,b,d+1,k)])
    return count,depth


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions.')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--refine',choices=(0,1,2),type=int,default=0)
    refine=parser.parse_args().refine
    constants()
    print('Internal donation:',check_donation(refine),'closed intervals',flush=True)
    n,d=check_late(refine)
    print('Late payment:',n,'closed boxes; max depth',d)
    print('PASS: external gaps, internal columns and adjacent weights')
