"""Four-dimensional contact certificate. Python 3.9+, integers/Fraction only.
No external data or floating point. Proof of the interval reductions: enclosure.md.
"""
from fractions import Fraction as Q

def require(ok, why):
    if not ok: raise ArithmeticError(why)

PL=Q("13.076255689741187761084882255308")
PH=PL+Q(1,10**30)
VL=Q("0.082506908892869190391335186")
VH=VL+Q(1,10**27)
SCALE=10**54

def cube_root(v):
    x=4/v
    lo,hi=0,5*SCALE
    while hi-lo>1:
        k=(lo+hi)//2
        if k**3*x.denominator<=x.numerator*SCALE**3: lo=k
        else: hi=k
    l,h=Q(lo,SCALE),Q(hi,SCALE)
    require(l**3<=x<h**3,"cube root")
    return l,h

def power(v,p):
    # (1-v)^p=(1-v)^13 times a convergent binomial series,
    # with all nonconstant terms negative. The positive terms of the
    # subtracted tail have successive ratio below v<.1.
    require(0<v<Q(1,10) and 13<p<14,"power parameters")
    f=p-13
    term=f*v
    partial=1-term
    for j in range(1,46):
        term*=v*(j-f)/(j+1)
        partial-=term
    factor=(1-v)**13
    return factor*(partial-term*v/(1-v)),factor*partial

def test_value(v,p):
    ql,qh=cube_root(v)
    w0,w1=power(v,p)
    c=(1-1/p)*(1-v)
    return v*(3*ql-4)-c*(1-w0),v*(3*qh-4)-c*(1-w1)

def derivative(a,b):
    q0,q1=cube_root(b)[0],cube_root(a)[1]
    w0,w1=power(b,PH)[0],power(a,PL)[1]
    h0=1-(PH+1)*w1
    h1=1-(PL+1)*w0
    require(h0<h1<0,"derivative signs")
    return 2*q0-4+(1-1/PH)*h0,2*q1-4+(1-1/PL)*h1

def decimal(x,places):
    mult=10**places
    k=x*mult
    require(k.denominator==1,"decimal exactness")
    return f"{k.numerator//mult}.{k.numerator%mult:0{places}d}"

def main():
    require(13<PL<PH<Q(131,10) and 0<VL<VH<Q(1,10),"brackets")
    require(derivative(VL,VL)[1]<0<derivative(VH,VH)[0],"contact changes sign")
    slope=max(map(abs,derivative(VL,VH)))
    require(slope<Q(1,10**24),"slope enclosure")
    lower=test_value(VL,PL)[0]-slope*(VH-VL)
    require(test_value(VL,PL)[0]-Q(1,10**24)*(VH-VL)>Q(1,10**33),"rounded lower margin")
    upper=test_value(VL,PH)[1]
    require(lower>Q(1,10**33) and upper<-Q(1,10**33),"strict opposite signs")
    print("R4:",decimal(PL,30),decimal(PH,30))
    print("v4:",decimal(VL,27),decimal(VH,27))
    print("PASS: slope under 1e-24 on the contact box; both residual margins exceed 1e-33.")
    return PL,PH,VL,VH

if __name__=="__main__": main()
