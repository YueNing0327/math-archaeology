"""Rigorous residue certificate excluding the limiting coefficient 3.
Only integers and rational operations, including the enclosures of sinc and pi.
"""
from fractions import Fraction as F
import json


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def atan_inverse(q, n):
    return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))


# Machin; consecutive partial sums bracket arctan(1/q).
twice=2*F(1,5)/(1-F(1,5)**2)
four=2*twice/(1-twice**2)
check((four-F(1,239))/(1+four*F(1,239))==1, 'Machin tangent')
PI = F('3.14159265358979323846')
check(PI < 16*atan_inverse(5,20)-4*atan_inverse(239,21), 'pi lower')
check(PI+F(1,10**20) > 16*atan_inverse(5,21)-4*atan_inverse(239,20), 'pi upper')


def sinc_pi_sqrt(x):
    """Enclose sin(pi sqrt x)/(pi sqrt x) using its series and |sinc'| <= 1/2."""
    check(0<x<36, 'range')
    r=PI**2*x
    term=mid=F(1)
    for k in range(1,61):
        term *= -r/(2*k*(2*k+1))
        mid += term
    check(r<122*123, 'tail decreasing')
    err=abs(term)*r/(122*123)+F(3,10**20)
    return mid-err,mid+err


def certify():
    h=F(273,1000)
    n=256
    v,l,r=F('0.93'),F('5.12'),F(9)
    a,c=7561,F('0.038')
    pts=[(v+1,a),(v,-a),(l,1),(r,-c)]
    constant=c*(r-3)**2-(l-4)**2
    check(constant==F('0.1136') and v>0 and 4<=l<=r and min(a,c)>0,'three inequalities')
    check(h*16>4 and n>=64 and 7**2*h>r,'all remaining sample points in tail')
    check(all(x!=k*k*h for x,_ in pts for k in range(7)), 'test point off lattice')
    def W(t):
        return t*((t-1)*(t-2)*(t-3))**2
    def R(t):
        return (t-h)*(t-4*h)*(t-9*h)*(t-25*h)
    grid=[]
    scale=10**11
    for x,w in pts:
        lo,hi=sorted(w*W(x)*s/R(x) for s in sinc_pi_sqrt(x/h))
        l=int(lo*scale//1)
        u=-int(-hi*scale//1)
        check(u-l<=2, 'enclosure too wide')
        grid.append((x,F(l,scale),F(u,scale)))
    check(sum(max(abs(l),abs(u)) for _,l,u in grid)<21, 'tail weight')
    bound=constant
    for k in range(4,n+1):
        if k==5:
            continue
        t=h*k*k
        m=2*(-1)**k*t*R(t)/W(t)
        w=sum(max(m*l/(x-t),m*u/(x-t)) for x,l,u in grid)
        # Both possible tail endpoints are nonnegative.
        bound+=max(w*(t-4)**2,w*(t-3)**2)
    check(bound<-F(6348,10**6),'partial sum')
    # |D_k - 1| <= 50/k^2, 1 <= t/(t-x) <= 1+34/k^2.
    check(h*n*n>9 and sum((1,4,9,25))+8<=50, 'tail factors')
    check(F(2,1)/(h-3*F(1,n*n))<8,'lower tail')
    check(F(6,1)/(h-6*F(1,n*n))<50,'upper tail')
    check(F(9,1)/(h-9*F(1,n*n))<34,'shift')
    check(50+34+50*34*F(1,n*n)<100,'combined tail')
    debit=2*21/(h*n**2)+2*21*100/(3*h*n**3)
    check(debit<F(2654,10**6) and bound+debit<-F(3,1000),'tail debit')
    check(PI**2>4*h*F('3.00634')**2,'comparison with 3')
    check(PI**2>4*h*F('3.00634317209')**2 and
          (PI+F(1,10**20))**2<4*h*F('3.00634317210')**2, 'normalization b/2')
    return {'h':str(h),'through':n,'coefficient_scale':scale,
            'gamma_intervals':[[str(x),int(l*scale),int(u*scale)] for x,l,u in grid],
            'partial_upper_millionths':(bound*10**6).__ceil__(),
            'tail_upper_millionths':(debit*10**6).__ceil__(),
            'strict_upper_on_nonnegative_quantity':'-3/1000',
            'strict_lower_bound_kappa':'3.00634',
            'pi_over_two_sqrt_h':['3.00634317209','3.00634317210']}


if __name__=='__main__':
    print(json.dumps(certify(),indent=2))
