"""Local angular transport at the 17 knots 1+i/16. No floating point.

Python 3.10+, standard library. The proof uses the separately certified
base value from verify_seven_grid.py. This program verifies the increase.
"""
from itertools import combinations
from math import comb, factorial, isqrt
from fractions import Fraction as Q

KNOTS = 17
M = 7
D = 10**36            # scale for raw kernel and derivatives
ERR = 10**6           # entrywise error in units 1/D
P = 10**10            # scale for slopes, coefficients, etc.
N = 34
F = [factorial(i) for i in range(N+1)]
H = 465*10**4         # h=0.000465
L1 = 107*10**8        # 1.07
L2 = 32*10**9         # 3.2
BASE = Q(934985607,10**12)


def require(ok):
    if not ok:
        raise ArithmeticError("failed bound")


def up(a,b):
    return (a+b-1)//b


def sqrt_up(a,b):
    require(0<=a and 0<b)
    return 1+isqrt(a//b)


def decimal(x):
    return f"{x//P}.{x%P:010d}"


def kernel(i,j,p,order):
    """Floor each factorial summand. Order -1 means derivative in x.
    Others give mixed derivatives (0,0), (1,1), (2,2) at x=i/p,y=j/p.
    """
    a=2*p
    total=0
    for n in range(1,N+1):
        for m in range(1,N+1):
            t=n*i-m*j
            u=t*t
            b=a*a+u
            if order==0:
                num,den=a*a,b
            elif order==-1:
                num,den=-2*n*p*a*a*t,b*b
            elif order==1:
                num,den=2*n*m*p*p*a*a*(a*a-3*u),b**3
            elif order==2:
                num,den=24*(n*m*p*p)**2*a*a*(a**4-10*a*a*u+5*u*u),b**5
            else:
                raise ValueError(order)
            total+=D*num//(den*F[n]*F[m])
    return total


def curve_check():
    require(Q(N*N,D)+Q(72,F[N-1]) < Q(ERR,D))
    require(Q(272,100)**2*25*720 < 46**2*64)
    steps=512
    for k,goal,speed in [(2,L2,46*P),(1,L1,L2)]:
        worst=max(kernel(i,i,steps,k) for i in range(steps,2*steps+1))
        bound=sqrt_up((worst+ERR)*P*P,D)+up(speed,2*steps)
        require(bound<goal)
        print("Derivative",k,"<=",decimal(bound))
    require(2*H*L1*1000 < P*P)
    require(2200*BASE>2)
    require(H==P*465//1000000 and L1==P*107//100 and L2==P*32//10)


def knot_table():
    grid=range(16,33)
    gram=[[kernel(i,j,16,0)-(M*ERR if i==j else 0) for j in grid] for i in grid]
    first=[[kernel(i,j,16,-1) for j in grid] for i in grid]
    square=[kernel(i,i,16,1) for i in grid]
    require(all(gram[i][j]==gram[j][i] for i in range(KNOTS) for j in range(KNOTS)))
    return gram,first,square


def border(previous, col, value):
    """Determinant and adjugate of one more leading block (raw scale D)."""
    det,a=previous
    if not col:
        require(value>0)
        return value,[[1]]
    t=[sum(x*y for x,y in zip(row,col)) for row in a]
    new=det*value-sum(x*y for x,y in zip(col,t))
    require(new>0)
    b=[[(new*v+u*w)//det for v,w in zip(row,t)]+[-u] for row,u in zip(a,t)]
    return new,b+[[-x for x in t]+[det]]


def estimates(ids, block, first, square):
    """Return d_i bounds and upper bounds for |interpolation coefficients|,
    their row sums and derivative residuals. Rounding all bounds upward.
    """
    det,a=block
    diag=[sqrt_up(P*P*D*row[i],det) for i,row in enumerate(a)]
    require(max(diag)<=10**6*P)
    result={}
    for i in ids:
        v=[first[i][k] for k in ids]
        nums=[sum(x*y for x,y in zip(row,v)) for row in a]
        require(sum(map(abs,nums))<=10**5*det)
        vec={k:up(P*abs(u),det)+1 for k,u in zip(ids,nums)}
        nom=square[i]*det-sum(u*w for u,w in zip(nums,v))
        rem=sqrt_up((nom+10**18*det)*P*P,D*det)
        result[i]=(sum(vec.values()),rem,vec)
    return diag,result


def slope_bound(ids,diag,options):
    """All ordinary scalars on the scale P. k runs over ten times
    the right endpoint of an interval for the direction difference.
    """
    all_rows=options[ids]
    local={}
    for i in ids:
        order=sorted(ids,key=lambda j:abs(i-j))
        local[i]=[(0,L1,{})]+[options[tuple(sorted(order[:k]))][i]
                              for k in range(2,len(ids)+1)]
    term=up(H*H*L2,2*P*P)
    initial=P+2200*up(H*L1,P)
    factor={i:up(x*initial,P) for i,x in zip(ids,diag)}
    # |(z at knot i)| <= factor[i] * B, for B = ||Uz||.
    for _ in range(2):
        previous=factor
        factor={}
        for i,d in zip(ids,diag):
            s=sum(previous[j]*all_rows[j][2][i] for j in ids)
            factor[i]=min(previous[i],up(d*(P+2200*term),P)+up(H*s,P*P))
    # First bound on the derivatives at the grid points, relative to a
    # right endpoint >= 0.2. Then substitute in Taylor's formula once.
    crude={i:min(e+up(l*(P//200+up(H*L1,P)),P) for l,e,v in local[i]) for i in ids}
    costs=[]
    for i in ids:
        costs.append([(up(l,1000),e+up(H*L2,P)+up(term*l,P)
                      +up(H*sum(u*crude[j] for j,u in vec.items()),P*P))
                      for l,e,vec in local[i]])
    best=up(L1,10)
    for k in range(2,21):
        # B=2*delta/a^2 <= 1/(5*(k-1)^2).
        cap=5*(k-1)**2
        scores=sorted(((min(c+up(k*u,10) for c,u in rows),up(factor[i],cap))
                       for i,rows in zip(ids,costs)),reverse=True)
        left=P
        total=0
        for val,t in scores:
            mass=min(left,t)
            left-=mass
            total+=mass*val
            if not left:
                best=max(best,up(total,P))
                break
    return best


def main():
    curve_check()
    gram,first,square=knot_table()
    # Bounds in estimates: exact derivatives of the projection are within
    # 1/P of the rational coefficients, and the residual square is at most
    # the nominal one plus 10^(-18).
    require(7*10**12*(1+8*10**5)*ERR*P < D)
    require((1+2*10**5+8*10**10)*ERR < 10**18)
    prev={(): (1,[])}
    options={}
    worst=0
    count=0
    for k in range(1,M+1):
        layer={}
        result=(0,None)
        n=0
        for ids in combinations(range(KNOTS),k):
            t=ids[-1]
            block=border(prev[ids[:-1]],[gram[t][j] for j in ids[:-1]],gram[t][t])
            if k<M:
                layer[ids]=block
            diag,options[ids]=estimates(ids,block,first,square)
            bound=slope_bound(ids,diag,options)
            if k==M:
                del options[ids]
            result=max(result,(bound,ids))
            n+=1
        require(n==comb(KNOTS,k))
        print("Knots",k,"sets",n,"slope <=",decimal(result[0]),"at",result[1],flush=True)
        worst=max(worst,result[0])
        count+=n
        prev=layer
    print("Sets checked:",count)
    final=max(BASE+Q(worst*H,P*P),Q(2*H*L1,P*P))
    upper=up(final.numerator*P,final.denominator)
    require(upper<P//1000)
    print("Maximum displacement:",decimal(H))
    print("Grid gap plus transport <=",decimal(upper))


if __name__=="__main__":
    main()
