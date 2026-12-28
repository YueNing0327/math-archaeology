"""Transfer scalar estimates from nine sites to the full sign cone.
First verify verify_axis_bound.py.  Standard-library arithmetic only.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from scalar_credit import checks, universe, require, decimal

P=Q(1120,10**6)
T=Q(1,1000)
B=Q(999688330,10**12)
R=Q(21,10**7)


def example():
    from verify_deletion import gram_bounds, shift_inverse
    nodes=[10**6+Q(10**6*j,128) for j in (0,8,24,43,63,84,103,120,128,104)]
    low,err=gram_bounds(nodes)
    base=shift_inverse([r[:9] for r in low[:9]],0)
    # Cross Gram: retain the test at 103, but place the seventh mass at 104.
    v=[sum(a*low[j][9] for j,a in enumerate(row)) for row in base]
    require(v[6]>0)
    inv=[[a-(v[i]-int(i==6))*b/v[6] for a,b in zip(row,base[6])]
         for i,row in enumerate(base)]
    cols=(0,1,2,3,4,5,9,7,8)
    require(all(sum(x*low[j][c] for j,x in enumerate(row))==int(i==k)
                for i,row in enumerate(inv) for k,c in enumerate(cols)))
    sigma=max(sum(map(abs,row)) for row in inv)
    signs=[(-1)**i for i in range(9)]
    lower=min(s*sum(a*b for a,b in zip(row,signs)) for s,row in zip(signs,inv))
    require(sigma<500000 and 9*err*sigma<1)
    require(lower-9*err*sigma*sigma/(1-9*err*sigma)>160693)
    require((P-B)*Q(259,10**5)<T-B)
    print('Outer-window example with t_7=104: signed inverse coefficients > 160693')


def main():
    example()
    trials={}
    for _,table in checks():
        for case,(rho,mu,m) in table.items():
            div=max(1,mu)
            a=P-(P-rho)/div
            b=1+(m-1)/div
            require(b>0)
            trials.setdefault(case,[]).append((a,b))
    require(set(trials)==universe() and len(trials)==1984)
    def worst(f):
        return max(min(f(a,b) for a,b in arr if a<B) for arr in trials.values())
    base=worst(lambda a,b:a)
    small=worst(lambda a,b:a+R*b)
    slope=worst(lambda a,b:1+(b-1)*(P-B)/(P-a))
    print('Long nine-site cases',len(trials))
    print('Constant for W zero, plus absolute scalar:',decimal(base,True))
    print('Constant at r <= 2.1e-6, plus absolute scalar:',decimal(small,True))
    print('Long branch slope at intercept .000999688330:',decimal(slope,True))
    require(base<=Q(939551,10**9) and small<=B)
    require(slope<=21 and B+21*Q(14,10**9)<T)
    print('No positive nine-coordinate kernel: sufficient W norm <= 1.4e-8')
    print('All supports: sufficient if .000120311670*alpha + 21*r <= .000000311670')


if __name__=='__main__':
    main()
