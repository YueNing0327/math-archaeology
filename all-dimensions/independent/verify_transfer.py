"""Continuous scalar certificates, standard library integer and Fraction arithmetic."""
from fractions import Fraction as F


def kernel():
    n = 32768
    for j in range(n):
        # omega_9.5(j/n) <= a/b via sqrt(1-v) >= 1-v/2-v^2/8-v^3/16-5v^4/16.
        def upper(i):
            y = 16*n**13
            root = 16*n**4-8*i*n**3-2*i**2*n*n-i**3*n-5*i**4
            return 17*(y-root*(n-i)**9), 19*y
        a,b = upper(j+1)
        assert 5*(a*n-j*b) <= 3*n*b
        assert 25*(n-j)*(a*n-j*b) <= 12*n*n*b
        if j:
            assert 64*(n-j)**2*a*a <= 169*j*n*b*b
        else:
            assert 64*289 <= 169*4*n
        if 4*j<n:
            a,b = upper(j)
            c,d = ((n-j)*a,j*b) if j else (17,2)
            assert (j+1)*(25*c+76*d)**3 <= 54*n*(25*d)**3
    print("omega, gap, tail / sqrt, small s:", n,n,n,n//4)


def tangents():
    for t,a,b in [(F(12,5),F(2,5),F(12,5)),(F(13),F(7,100),F(4))]:
        z = 1/(1+t)
        v = t/(2+t)
        log_upper = 2*(sum(v**(2*i+1)/(2*i+1) for i in range(64))
                       +v**129/129/(1-v*v))
        f = F(17,19)*(log_upper+sum((1-z**i)/i for i in range(1,9))+(1-z**8)/16)
        slope = F(17,19)*((1-z**9)/t+z**9/2)
        assert slope<=a and f-t*slope<=b
    print("two H tangents: pass")


def intervals():
    # coordinate z=sqrt(L); monotone bounds on each piece
    def pos(x):
        return max(F(0),x)
    for low,high,eg,eb,external in [
        (F(1,2),F(708,1000),F(1,5),F(7,200),False),
        (F(707,1000),F(949,1000),F(0),F(0),True)
    ]:
        def good(z):
            return pos(2+eg/2-1/z)**2
        def bill(z):
            t = 2+eb/2-1/z
            return min(F(12,25)+pos(t)**2,F(3,5)+pos(t-F(3,10))**2)
        stack=[(low,high,0)]
        count=depth=0
        while stack:
            x,y,k=stack.pop()
            charge = pos(F(9,10)-x*x)**2/4 if external else F(0)
            if x**4-y*y*good(y) >= pos(bill(y)-good(x))**2/4 + charge:
                count+=1
                depth=max(depth,k)
            else:
                assert k < 25,(x,y,x**4-y*y*good(y),pos(bill(y)-good(x))**2/4 + charge)
                mid=(x+y)/2
                stack.extend([(x,mid,k+1),(mid,y,k+1)])
        print("medium-L:", count, "intervals, depth", depth)
    assert F(707,1000)**2 < F(1,2) < F(708,1000)**2
    assert F(949,1000)**2 > F(9,10)
    assert F(22,100)*F(21,10)**2 < 1
    assert F(22,100)*F(2,10000) > (F(1,100)+F(2,10000))**2/4
    assert 2*F(22,100)-F(2,10000) > F(4,100)*(F(17,2)+F(7,200))
    assert F(13,8) < 4*F(141,100)-4
    assert F(141,100)**2 < 2
    assert F(17,4)*F(4,27) < 1
    assert F(17,4)/4 < F(11,10)**2
    assert F(11,10)<4-2*F(142,100)
    assert F(142,100)**2>2
    assert F(3,5)**2/(2*F(6,5)*F(17,100)) < 1
    print("auxiliary rational inequalities: pass")


if __name__=="__main__":
    kernel()
    tangents()
    intervals()
