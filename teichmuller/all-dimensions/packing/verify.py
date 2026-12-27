"""Checks for the row allocation note. Pure Python 3.11+."""
from fractions import Fraction as F
from itertools import product
from random import Random
from packing import allocate


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def omega(p,v):
    return F(p-1,p)*(1-(1-v)**p)


def slit():
    u,d,b=F(23,32),F(1,32),F(1,1024)
    s,v=1-d,1-u-d
    cap=b+u*(s+1/s-2)+v*(1/s-1)
    need=d*omega(3,1-(u+d)/F(15,16))
    check(need==F(61,6000)>cap==F(5,512),"p=3")
    check(b+(1-b)*d>=d and b+b*(1-b)<=1,"transfer")
    print("p=3: row cost >",need,"> all local resources",cap)
    cap=F(1,8)+F(1,8)*(1+2+2+2-4)
    need=F(7,8)*omega(9,1-F(7,8)/F(63,64))
    check(need==F(1772419327,3486784401)>cap==F(1,2),"p=9")
    check(2*F(1,8)<=F(1,2),"transfer")
    print("p=9: row cost >",need,"> all local resources",cap)


def holes():
    # Worst bounds: demand = whole missing length minus the direct wall;
    # donor offers only 1-b per unit base. The uppermost bands stay full.
    total=0
    for mask in range(1<<9):
        incidence=[[j for j in range(3) if mask & (1<<(3*i+j))] for i in range(3)]
        b=F(sum(bool(row) for row in incidence),4)
        requests=[max(F(0), F(len(row),4)-b)/4 for row in incidence]
        supply=[(1-b)/4 if any(j in row for row in incidence) else F(0)
                for j in range(3)]
        shortage,_,_,_=allocate(requests,supply,incidence)
        check(not shortage,("unpaid",mask))
        total+=any(requests)
    print("All 512 masks covered; nonzero residual upper bound in",total,"masks.")


def cuts():
    rng=Random(124)
    for _ in range(200):
        n,m=rng.randint(1,7),rng.randint(1,7)
        d=[F(rng.randrange(7),3) for i in range(n)]
        c=[F(rng.randrange(9),4) for j in range(m)]
        nbr=[[j for j in range(m) if rng.randrange(2)] for i in range(n)]
        loss,I,J,flow=allocate(d,c,nbr)
        brute=max(sum(d[i] for i in range(n) if bits[i])-
                  sum(c[j] for j in {j for i in range(n) if bits[i] for j in nbr[i]})
                  for bits in product((0,1),repeat=n))
        check(brute==loss==sum(d)-sum(flow.values()),"cut mismatch")
        check(set(J)=={j for i in I for j in nbr[i]},"bad neighborhood")
        for i in range(n):
            check(sum(flow.get((i,j),0) for j in nbr[i])<=d[i],"overfill")
        for j in range(m):
            check(sum(flow.get((i,j),0) for i in range(n))<=c[j],"reuse")
    print("All 200 rational networks match exhaustive cuts.")


if __name__=='__main__':
    slit()
    holes()
    cuts()
