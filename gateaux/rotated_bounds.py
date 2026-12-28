"""Combine the exact radius, the eight-site bound, and the shifted-sphere test."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rotating_center import lower_root, show, require

# All lengths (including sphere displacements) are times 1000.
BOUND = Q(".60666")


def test(row, mismatch):
    z, s, Z, h, eta, D = map(Q, row)
    require(0 < z < Z < s and 0 <= mismatch < Q(1,2))
    y = (z*(1-2*mismatch)/BOUND)**2 - 1
    require(y > 0 and eta>=0 and 2*eta*Z < Q(".2"))
    d2 = (s-z)**2/y
    def margin(x, d):
        return Q(".2")*x+Q(".01")-eta*x*x-D-(1+eta)*d
    near, far = margin(z, 0), margin(s, d2)
    require(near>0 and far>0)
    length2 = s*s+d2
    require(length2<Q("2.245")**2)
    b = (s-z)/y + h*(s+(s-z)/y)/lower_root(length2)
    require(b >= h > 1)
    sphere = (2*(s+b)-eta*(s+b)**2-b*b-d2
              -(2*(Z+h)-eta*(Z+h)**2-h*h))
    require(sphere>0)
    print(int(mismatch*100), int(z*1000), int(s*1000), show(y),
          show(near), show(far), show(sphere), show(Q("2.245")**2-length2))


if __name__ == '__main__':
    print("Mismatch %, cutoff x1000, s x1000, y floor; near, far, sphere, length-square margins")
    for pct, z, s, zi, si in [
          (0, "1.216", "1.954", "1.138", "2.152"),
          (5, "1.287", "1.989", "1.222", "2.157"),
          (10,"1.371", "2.037", "1.316", "2.039"),
          (15,"1.473", "1.964", "1.413", "1.811"),
          (20,"1.557", "1.680", "1.486", "1.571")]:
        test([z,s,"1.570","1.505",".006",".195"], Q(pct,100))
        test([zi,si,"1.495","1.450","0","0"], Q(pct,100))
