"""Extract a small exact obstruction and a minimum-budget repair.

Usage: python -B diagnose.py face-six-proof.json [--full]
Input: a solver.py JSON certificate, not a raw table. No LP is run.
With --full the output is a solver.py certificate with the reduced dual.
"""
import argparse
import json
from itertools import combinations, permutations
from pathlib import Path
from fractions import Fraction as Q
import solver


def score(y, cycle):
    return sum(y[i][j] for i,j in solver.arcs(cycle))


def positive(y, H):
    """Positive cycles must be replacements of at most two positions."""
    n, m = len(y), len(H)
    outer = sorted(set(range(n)).difference(H))
    records = {}
    for count in range(3):
        for positions in combinations(range(m),count):
            for labels in permutations(outer,count):
                route = list(H)
                for index, v in zip(positions,labels):
                    route[index] = v
                value = score(y,route)
                if value <= 0:
                    continue
                pair = solver.missed_pair(n,route)
                solver.require(pair not in records,"unexpected two positive cycles per pair")
                records[pair] = value, route
                if count == 2 and (positions[1]-positions[0]) not in (1,m-1):
                    # Put the first replaced vertex at position m (one-based).
                    start = positions[0]+1
                    order = H[start:]+H[:start]
                    yield (order,*labels,positions[1]-positions[0])
    yield records


def four_prices(order, A, B, b):
    """Four-term dual (upper.md, equation 11), using the actual labels."""
    m = len(order)
    y = solver.zeros(m+2)
    for j,v in enumerate(order,1):
        y[v][A] = -int(j!=m-1)
        y[A][v] = int(j==1)-int(j==m)
        y[v][B] = -int(j<=b and j!=b-1)
        y[B][v] = int(j<b or j==b+1)-1
        for i,u in enumerate(order,1):
            if i==j:
                continue
            y[v][u] = int(j==m and i==1) if i==1+j%m else -int(i>j)
    y[B][A] = -1
    return y


def compress(obj):
    D = solver.verify(obj)
    q,t = solver.parse(obj["table"],obj["budget"])
    n = len(q)
    c = solver.zeros(n)
    if D:
        y = solver.matrix(obj["y"],n,"y")
        H = next([v-1 for v in term["cycle"]] for term in obj["cycles"]
                 if len(term["cycle"])==n-2 and score(y,[v-1 for v in term["cycle"]])==1)
        projections, records = [], {}
        *projections,records = positive(y,H)
        if projections:
            y = four_prices(*projections[0])
            *_, records = positive(y,H)
        solver.require(len(records)<=n-1, "too many prices")
        for (i,j), (price,_) in records.items():
            c[i][j] = c[j][i] = price
    else:
        y,records,projections = solver.zeros(n),{},[]
    updated = dict(obj,y=y,c=c)
    solver.verify(updated)
    X = solver.matrix(obj["X"],n,"X")
    repair = [{"pair":[i+1,j+1],"add":X[i][j]-t[i][j]}
              for i,j in combinations(range(n),2) if X[i][j]>t[i][j]]
    cuts = [{"pair":[i+1,j+1],"coefficient":v,"limit":t[i][j],
             "cycle":[u+1 for u in C]} for (i,j),(v,C) in sorted(records.items())]
    value = sum(y[i][j]*q[i][j] for i,j in permutations(range(n),2))
    solver.require(sum(x["add"] for x in repair)==D and
                   value-sum(x["coefficient"]*x["limit"] for x in cuts)==D,
                   "inconsistent repair or cut")
    updated["diagnosis"] = {"minimum_extra":D,"necessary_weighted_sum":value,
                            "terms":cuts,"one_repair":repair,
                            "used_four_term_projection":bool(projections)}
    return updated


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path)
    p.add_argument("--full",action="store_true")
    a=p.parse_args()
    try:
        data=compress(solver.read(a.file))
        print(json.dumps(data if a.full else data["diagnosis"],default=str,indent=2))
    except (OSError,TypeError,KeyError,ValueError,ZeroDivisionError) as e:
        p.error(str(e))
