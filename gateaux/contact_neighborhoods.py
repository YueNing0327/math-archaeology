"""Transport the nine contacts into the seven-point test. Rational operations only."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from alternating_width import (H, UNIT, FULL, PROJ, old, derivatives, require)
from verify_groups import deletion_chain, integer_gram, MICRO, COST_SCALE

RHO = Q(1, 10**48)
DELTA = Q(1, 2*10**6)
SLOPE = Q("2.134")
SITE = Q(".000939")
RADIUS = Q(".000028")


def verify(X, label):
    require(MICRO == 10**6 and COST_SCALE == 10**15)
    t = [Q(x,H) for x in X]
    require(all(b-a+2*RHO < 22 for a,b in zip(t,t[1:])))
    ideal = [1+x/128 for x in t]
    nodes = [round(x*MICRO) for x in ideal]
    require(all(abs(x-Q(n,MICRO))+RHO/128 < DELTA for x,n in zip(ideal,nodes)))
    print(label, "rounded nodes x1e6:", nodes)
    chain = Q(deletion_chain(integer_gram(nodes)),COST_SCALE)
    full = derivatives(X,False)[0]
    projected = derivatives(X,True)[0]
    inv, den = old.spline.inverse(projected)
    # At the actual contact positions each entry differs by <1e-45.
    sigma = max(Q(sum(map(abs,row))*UNIT,den) for row in inv)
    err = Q(1,10**45)
    require(sigma < 10**7 and 9*err*sigma < Q(1,2))
    inv_err = 18*err*sigma*sigma
    abs_sum = Q(sum(sum(map(abs,row)) for row in inv)*UNIT,den)+81*inv_err
    b = Q(".000606")
    require(b*b*abs_sum < 1)
    e2 = Q(max(full[i][i]-projected[i][i] for i in range(9)),UNIT)+2*err
    cost = chain+SLOPE*DELTA+e2/(2*b)
    require(0 < e2 and cost < SITE)
    print("All-sign projected gap ceil x1e12:", -(-cost*10**12//1))


def separation():
    require(SITE+SLOPE*RADIUS < Q(".001"))
    # Minimum of the two certified rows in the equality proof, section 5.3.
    remote = Q(4980,10**15)-Q(1,10**12)
    interior = Q(1201919,10**15)-Q(1,10**9)
    endpoint = Q(270195096,10**15)-Q(1,10**9)
    k, slope = Q("1.6e-6"), Q("1e-11")
    require(remote/4 > slope*Q(11,128))
    require(min(interior/2,endpoint)*256**2/4 > k)
    saving = slope*RADIUS-slope**2/(4*k)
    require(saving > Q("2.6e-16"))
    print("Tube bound x1e9:", (SITE+SLOPE*RADIUS)*10**9)
    print("Tail saving lower x1e21:", saving*10**21)


if __name__ == "__main__":
    verify(FULL, "Full")
    verify(PROJ, "P0")
    separation()
