"""Turning the supporting direction inside a fixed nine-site affine hull."""
from fractions import Fraction as Q
from math import isqrt

# First column: 1000*z0; second: 1000*s; third: 1000*upper bound for ||u||^2.
p0_rows=[
    (0,1623,50480),(500,1639,24640),(1000,1680,8570),
    (1297,1741,3539),(1300,1742,3500),(1400,1777,2500),(1450,1798,2100),
    (1490,1816,1840),(1500,1821,1770),(1510,1826,1710),
    (1520,1817,1660),(1530,1783,1600),(1540,1747,1520),
    (1550,1706,1440),(1555,1684,1390),(1560,1659,1330),
    (1565,1630,1250),(1568,1606,1180),(1569,1595,1140)]
true_rows=[
    (0,1543,48000),(500,1558,22350),(1000,1599,6980),
    (1242,1650,3160),(1300,1670,2550),(1400,1711,1770),(1450,1700,1470),
    (1490,1546,1090)]
EPS=Q(16,1000)
def require(ok):
    if not ok:
        raise ArithmeticError('rational inequality failed')
def lower_root(x):
    require(x>0)
    return Q(isqrt(x*10**32//1),10**16)
def show(x):
    return str(x*10**9//1)+'/1e9'

def verify(label,rows,Z,H,eta):
    print(label,'z0 x1000, s x1000, ||u||^2 x1000, face slack, sphere slack, affine distance floor')
    for row in rows:
        z0,s,y=[Q(v,1000) for v in row]
        require(0<=z0<Z<s and y>0)
        d2=(s-z0)**2/y
        face=2*EPS*s+EPS**2-d2
        b=(s-z0)/y+H*(s+(s-z0)/y)/lower_root(s*s+d2)
        require(b>=H>1)
        sphere=2*(s+b)-eta*(s+b)**2-b*b-d2-(2*(Z+H)-eta*(Z+H)**2-H*H)
        require(face>0 and sphere>0 and s*s+d2<Q(2245,1000)**2)
        print(*row, show(face), show(sphere), show(lower_root(z0*z0/(1+y))) if z0 else 0)

def alternating():
    import sys,json
    from pathlib import Path
    here=Path(__file__).resolve().parent
    sys.path.insert(0,str(here))
    from verify_circuits import positive_curve,certified,prepare,decimal
    F,S=positive_curve()
    row=json.loads((here/'verify_circuits.json').read_text(encoding='utf8'))[0]
    require(row[:4]==[0,128,0,128] and all(x==0 for x in row[4]))
    lc,gl,_=certified(row,F,prepare(S))
    print('Alternating radius x1000 <=',decimal(lc*1000,True))
    return 1000*lc
def application(rows,first,lc):
    y=Q(next(v[2] for v in rows if v[0]==first),1000)
    floor=lower_root((Q(first,1000)**2)/(1+y))
    require(floor>Q(608678,10**6)>lc)
    print('Alternating: z <',Q(first,1000),'; floor >=',show(floor))
    for bar in [Q(1,10),Q(2,10),Q(3,10)]:
        valid=[Q(a,1000) for a,s,y0 in rows if
               (1-2*bar)*Q(a,1000)>0 and
               (1-2*bar)**2*Q(a,1000)**2>lc**2*(1+Q(y0,1000))]
        if valid: print('Mismatch <=',bar,': z below',min(valid))

if __name__=='__main__':
    verify('P>=P0',p0_rows,Q(1570,1000),Q(1505,1000),Q(6,1000))
    verify('P=I',true_rows,Q(1495,1000),Q(1450,1000),Q(0))
    lc=alternating()
    application(p0_rows,1297,lc)
    application(true_rows,1242,lc)
