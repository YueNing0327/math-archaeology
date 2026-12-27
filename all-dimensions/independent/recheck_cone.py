"""Independent uniform rational covers of the seven scalar inequalities in
../packing/cone.md. For (9) and (10) the grid is in sqrt(L), not L.
Only the displayed ratios of already verified integer slacks are floats.
"""
if not __debug__:
    raise RuntimeError('Checks require running without -O')
from fractions import Fraction as R
from math import isqrt
N=1<<17
checks=[0]*4
slacks=[10.]*4
def add(index,d,n):
    assert d>=0,(index,d,n)
    checks[index]+=1
    slacks[index]=min(slacks[index],d/n)
def upper(j):
    denominator=(2*N-j)*N**9
    return 17*(denominator-2*(N-j)**10),19*denominator
for j in range(N):
    a,b=upper(j+1)
    h,k=(17,2) if not j else upper(j)
    if j: h,k=(N-j)*h,j*k
    add(0,6561*N*k*k-2500*(j+1)*h*h,2500*N*k*k)
    add(1,(3*N+5*j)*b-5*N*a,5*N*b)
    if 5*j<N:
        add(2,54*N*(200*k)**3-(j+1)*(200*h+607*k)**3,N*(200*k)**3)
    if 5*(j+1)>N:
        a=120*N*N+687*N*(j+1)-200*j*j
        add(3,54*j*j*200**3*N**4-a**3,200**3*N**6)
print('different uniform cover:',checks,slacks)
def positive(x): return max(0,x)
def G(t): return positive(R(21,10)-1/t)**2
def J1(t): return R(11,25)+positive(R(104,25)-2/t)/5
def J2(t): return R(3,5)+positive(R(43,25)-1/t)**2
def margin(x,y,j):
    if j<3:
        check = x**4 - y*y*G(y) - positive((J1 if j==1 else J2)(y)-G(x))**2/4
    else:
        check = x**4-y*y*(2-1/y)**2-(R(3,5)*(1/x-1)+R(9,50))**2/4-R(9,50)*(R(179,200)-x*x)**2
    return check
M=16384
for k,(v,z) in enumerate([(225,320),(320,500),(500,780)],1):
    a=isqrt(v*M*M//1000)
    b=isqrt(z*M*M//1000)+1
    m=min(margin(R(j,M),R(j+1,M),k) for j in range(a,b))
    assert m>0,(k,m)
    print("test",k,"boxes",b-a,"min certified margin",float(m))
