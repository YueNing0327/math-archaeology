"""One continuous target with an eight-point certificate and no seven-point one.

Reading error <=1e-5 is allowed. Python 3.10+ and local helper scripts.
By default verify the included table. --emit prints the CSV instead.
"""
from fractions import Fraction as Q
from importlib import import_module
from math import comb
from pathlib import Path
import argparse
import csv
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from compress_eight import solve, fixed, require
deletion = import_module("verify_deletion")
WEIGHTS = (89370853865, -176308098366, 158207098745, -134585371559,
           121839201102, -118789064955, 130608858384, -70291453024)
HEIGHTS = (2014523712026, -1998441328809, 1998441405045, -2004784292017,
           1998441403544, -1998441331760, 1998441401309, -2020078736496)
CENTERS, LAMBDA = deletion.WITNESSES[0]
READING_ERROR = Q(1,10**5)
PLATEAU = Q(16,10**6)
TAPER = Q(1,1024)
SLACK = Q(5,10**5)
HEAD = ["x","h","c","error"]


def rows():
    # Interleave the eight clusters. The last cluster extends to the left.
    for j in range(17):
        for i,center in enumerate(CENTERS):
            k=17 if i==0 else 16
            if j<k:
                yield (Q(center+(j if i<7 else -j),10**6), Q(HEIGHTS[i],10**12),
                       Q(WEIGHTS[i],10**12*k), READING_ERROR)


def verify():
    require(len(CENTERS)==len(HEIGHTS)==len(WEIGHTS)==len(LAMBDA)==8)
    require(sum(map(abs,WEIGHTS))==10**12)
    require(all(Q(b-a,10**6)>2*(PLATEAU+TAPER) for a,b in zip(CENTERS,CENTERS[1:])))
    g,e=deletion.gram_bounds(CENTERS)
    inv=deletion.shift_inverse(g,-8*e)
    w=[Q(n*(-1)**i,10**8) for i,n in enumerate(LAMBDA)]
    require(all(w[i]**2>=inv[i][i] for i in range(8)))
    total=sum(map(abs,w))
    q=deletion.sqroot(deletion.quad(g,w)+e*total**2-1,True)
    require(q>0)
    for i,row in enumerate(g):
        s=(-1)**i
        prediction=sum(x*y for x,y in zip(row,w))/q
        deviation=Q(HEIGHTS[i],10**12)-s*(2-SLACK)-prediction
        require(abs(deviation)+e*total/q<Q(1,10**12))
    print("All 8 deletions fit; a plateau and linear taper extend the bound to every 7 positions.")
    c=[Q(a,10**12) for a in WEIGHTS]
    nominal=sum(z*Q(y,10**12) for z,y in zip(c,HEIGHTS))
    cost=deletion.sqroot(deletion.quad(g,c)+e,True)
    seven_nominal=max(2-SLACK+2*PLATEAU+Q(1,10**12),Q(172,100)+2*TAPER)
    eight_nominal=nominal-cost-2*PLATEAU
    for error,limit in [(READING_ERROR,Q(2)),(Q(36,10**5),Q(2000347,10**6))]:
        seven=seven_nominal+error
        eight=eight_nominal-error
        require(seven<limit<eight)
        print("Error",fixed(error,5),"limit",fixed(limit,6),
              "missing one cluster <=",fixed(seven,12),"one per plateau >=",fixed(eight))
    require(eight_nominal-READING_ERROR>Q(20007,10000))
    with (HERE/"eight_example.csv").open(encoding="utf-8-sig",newline="") as stream:
        table=csv.reader(stream)
        require(next(table)==HEAD)
        supplied=[tuple(map(Q,r)) for r in table]
    require(supplied==list(rows()) and len(supplied)==129)
    require(len({x for x,_,_,_ in supplied})==129)
    for x,h,_,_ in supplied:
        require(abs(x-Q(CENTERS[HEIGHTS.index(h*10**12)],10**6))<=PLATEAU and 1<=x<=2)
    require(seven_nominal*10**12==int(seven_nominal*10**12))
    print("Detecting subsets of size 8:",17*16**7,"of",comb(129,8))
    print("CSV checked: exact nominal readings and normalized coefficients.")
    y,_,out=solve(supplied,compare=True)
    require(y>Q(20007,10000) and len(out)==8)
    require(len({h for x,h,c,e in out})==8)
    print("Confirmed: exactly one retained point per plateau.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit",action="store_true")
    if parser.parse_args().emit:
        writer=csv.writer(sys.stdout,lineterminator="\n")
        writer.writerow(HEAD)
        for x,h,c,e in rows():
            writer.writerow([fixed(x,6),fixed(h,12),str(c),fixed(e,5)])
    else:
        verify()
