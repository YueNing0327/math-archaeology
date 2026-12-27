"""Independent validation of cuts via removing unrelated caps and resolving."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from pathlib import Path
import solver
import diagnose
import single

ROOT = Path(__file__).resolve().parent


def check(q,t, *, face=False):
    n=len(q)
    result=solver.solve(q,t)
    compressed=diagnose.compress(result)
    diag=compressed["diagnosis"]
    S=sum(map(sum,q))
    relaxed=[[(S if i!=j else 0) for j in range(n)] for i in range(n)]
    fixed=[row[:] for row in t]
    for entry in diag["terms"]:
        i,j=(u-1 for u in entry["pair"])
        relaxed[i][j]=relaxed[j][i]=t[i][j]
    for entry in diag["one_repair"]:
        i,j=(u-1 for u in entry["pair"])
        fixed[i][j]+=entry["add"]
        fixed[j][i]+=entry["add"]
    solver.require(len(diag["terms"])<=(n//2 if face else n-1),"cut size")
    solver.require(solver.solve(q,relaxed)["D"]==result["D"],"reduced obstruction")
    if diag["one_repair"]:
        solver.require(solver.solve(q,fixed)["D"]==0,"repair")
    return diag


def main():
    q=solver.read(ROOT/"face-six.json")
    solver.require(not single.solve(q,all_pairs=True)["forced"],"no single obstruction")
    for mask in range(32):
        t=solver.read(ROOT/"face-six-budget.json")
        for i in range(5):
            t[i][5]=t[5][i]=int(bool(mask&(1<<i)))
        obj=check(q,t,face=True)
        solver.require(obj["minimum_extra"]==(0 if mask&26 else Q(1,2)),"face mask")
    x=diagnose.compress(solver.read(ROOT/"face-six-proof.json"))["diagnosis"]
    solver.require([(u["pair"],u["coefficient"]) for u in x["terms"]]==
                   [([2,6],Q(1,2)),([4,6],Q(1,2)),([5,6],1)],"face cut")
    print("All 32 choices for face 6; direct pair sweep, reduced constraints, repairs OK.")
    rng=Random(86)
    for m in range(4,10):
        n=m+2
        v=rng.sample(range(n),n)
        H=v[:m]
        p=[[0]*n for _ in range(n)]
        for x in (H[0],v[m]):
            for y in (H[2],v[m+1]):
                C=[x,H[1],y,*H[3:]]
                for i,j in solver.arcs(C):
                    p[i][j]+=1
        obj=check(p,solver.zeros(n))
        solver.require(obj["used_four_term_projection"] and obj["minimum_extra"]==4,
                       "four-term reduction")
    count=0
    for n in [5,6,7]:
        for _ in range(10):
            p=[[0]*n for _ in range(n)]
            for r in [n-2,n-2,rng.randrange(2,n+1)]:
                for i,j in solver.arcs(rng.sample(range(n),r)):
                    p[i][j]+=1
            t=solver.zeros(n)
            for i,j in combinations(range(n),2):
                t[i][j]=t[j][i]=Q(rng.randrange(3),5)
            obj=check(p,t)
            count+=int(obj["minimum_extra"]>0)
    print(f"6 four-term projections and 30 seeded exact cuts ({count} positive) validated.")


if __name__=="__main__":
    main()
