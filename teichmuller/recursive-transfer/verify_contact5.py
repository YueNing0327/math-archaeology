"""Five-dimensional rectangular contact certificate. Python 3.9+, integers/Fraction only.
No external data or floating point. Proof of the interval reductions: sharp-family.md.
"""
from fractions import Fraction as Q

def require(ok, why):
    if not ok: raise ArithmeticError(why)

PL=Q("9.410891279546937243068212449215")
PH=PL+Q(1,10**30)
VL=Q("0.100798846611384978140650101")
VH=VL+Q(1,10**27)
SCALE=10**54

def fourth_root(v):
    x=4/v
    lo,hi=0,5*SCALE
    while hi-lo>1:
        k=(lo+hi)//2
        if k**4*x.denominator<=x.numerator*SCALE**4: lo=k
        else: hi=k
    l,h=Q(lo,SCALE),Q(hi,SCALE)
    require(l**4<=x<h**4,"fourth root")
    return l,h

def power(v,p):
    # (1-v)^p=(1-v)^9 times a convergent binomial series,
    # with all nonconstant terms negative. The positive terms of the
    # subtracted tail have successive ratio below v<.11.
    require(0<v<Q(11,100) and 9<p<10,"power parameters")
    f=p-9
    term=f*v
    partial=1-term
    for j in range(1,46):
        term*=v*(j-f)/(j+1)
        partial-=term
    factor=(1-v)**9
    return factor*(partial-term*v/(1-v)),factor*partial

def test_value(v,p):
    ql,qh=fourth_root(v)
    w0,w1=power(v,p)
    c=(1-1/p)*(1-v)
    return v*(4*ql-5)-c*(1-w0),v*(4*qh-5)-c*(1-w1)

def derivative(a,b):
    q0,q1=fourth_root(b)[0],fourth_root(a)[1]
    w0,w1=power(b,PH)[0],power(a,PL)[1]
    h0=1-(PH+1)*w1
    h1=1-(PL+1)*w0
    require(h0<h1<0,"derivative signs")
    return 3*q0-5+(1-1/PH)*h0,3*q1-5+(1-1/PL)*h1

def decimal(x,places):
    mult=10**places
    k=x*mult
    require(k.denominator==1,"decimal exactness")
    return f"{k.numerator//mult}.{k.numerator%mult:0{places}d}"

def main():
    require(9<PL<PH<Q(9411,1000) and 0<VL<VH<Q(11,100),"brackets")
    require(derivative(VL,VL)[1]<0<derivative(VH,VH)[0],"contact changes sign")
    slope=max(map(abs,derivative(VL,VH)))
    require(slope<Q(1,10**24),"slope enclosure")
    lower=test_value(VL,PL)[0]-slope*(VH-VL)
    require(test_value(VL,PL)[0]-Q(1,10**24)*(VH-VL)>Q(1,10**33),"rounded lower margin")
    upper=test_value(VL,PH)[1]
    require(lower>Q(1,10**33) and upper<-Q(1,10**33),"strict opposite signs")
    print("R5:",decimal(PL,30),decimal(PH,30))
    print("v5:",decimal(VL,27),decimal(VH,27))
    print("PASS: slope under 1e-24 on the contact box; both residual margins exceed 1e-33.")
    return PL,PH,VL,VH

if __name__=="__main__": main()
