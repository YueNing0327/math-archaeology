"""A contour certificate. All arithmetic is rational; no sine or pi evaluation."""
from fractions import Fraction as F
import json


def require(ok, cause):
    if not ok:
        raise ArithmeticError(cause)


def bound(h, n):
    """Half-sum of the residues at positive grid points, scaled by b."""
    require(h>=F(29,100) and 16*h>4 and n>=64 and not n%2, 'grid assumptions')
    c=1/(25*h*h)
    # The four roots are at k=1,2,3,5.  The remaining signs are exact.
    part=F(0)
    for k in range(4,n+1):
        u=k*k*h
        p=(u-h)*(u-4*h)*(u-9*h)*(1-u/(25*h))
        s=(-1)**k*p
        endpoint=4 if s>0 else 3
        part+=s*(u-endpoint)**2 / (u*((u-1)*(u-2)*(u-3))**2)
    # 1-47/k^2 <= |actual term|/(c/k^2) <= 1+50/k^2 for k>n.
    require(F(2,1)/(h-3*F(1,n*n))<8,'lower tail')
    require(F(6,1)/(h-6*F(1,n*n))<50,'upper tail')
    debit=c*50/(3*n**3)
    require(part-debit>F(1,20000),'not enough margin')
    return {'h':str(h),'through':n,
            'finite_sum_lower_millionths':(part*10**6).__floor__(),
            'tail_debit_upper_millionths':(debit*10**6).__ceil__(),
            'strict_net_lower_bound':'1/20000'}


if __name__=='__main__':
    print(json.dumps(bound(F(27,50)**2,64),indent=2))
