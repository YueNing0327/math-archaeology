"""Prototype for a positive matrix of direction/position prices, standard library.
python -B box_budget.py
python -B box_budget.py costs.csv
CSV is square, n >= 2, no header. Entries are positive integers, fractions or
decimal strings. All displayed bounds are recomputed from rationals, not the
floating-point optimizer. A wide interval is a valid but weak certificate.
"""
from fractions import Fraction as Q
from math import sqrt, isfinite
from argparse import ArgumentParser
import csv


def margin(matrix, i):
    return sum(matrix[i]) - sum(row[i] for row in matrix)


def certify(costs, side):
    """Lower: a balanced minorant. Upper: one feasible box."""
    n = len(costs)
    if (n < 2 or len(side) != n or min(side) <= 0 or
            any(len(row) != n or min(row) <= 0 for row in costs)):
        raise ValueError("expected a strictly positive, square matrix and positive sides")
    scaled = [[Q(costs[i][j]) * Q(side[j]) / Q(side[i]) if i != j else Q(0)
               for j in range(n)] for i in range(n)]
    delta = [margin(scaled, i) for i in range(n)]
    supply = sum(max(Q(0),z) for z in delta)
    flow = [[scaled[i][j] - (max(Q(0),delta[i])*max(Q(0),-delta[j])/supply
                              if supply else Q(0))
             for j in range(n)] for i in range(n)]
    if min(map(min,flow)) < 0:
        flow = [[min(scaled[i][j],scaled[j][i]) for j in range(n)] for i in range(n)]
    if any(margin(flow,i) != 0 for i in range(n)) or not all(
            0 <= flow[i][j] <= scaled[i][j] for i in range(n) for j in range(n)):
        raise ArithmeticError("not a balanced, nonnegative minorant")
    diagonal = sum(Q(row[i]) for i,row in enumerate(costs))
    feasible = diagonal+sum(map(sum,scaled))/2
    balanced_bound = diagonal+sum(map(sum,flow))/2
    minimum = min(scaled[i][j] for i in range(n) for j in range(n) if i!=j)
    residual_bound = feasible-sum(z*z for z in delta)/(8*n*minimum)
    return max(balanced_bound,residual_bound),feasible


def propose(costs):
    # Only a proposal; correctness of the bounds does not need convergence.
    n = len(costs)
    side = [1.0]*n
    a = [[float(z) for z in row] for row in costs]
    for _ in range(200):
        change = 0.0
        for i in range(n):
            out = sum(a[i][j]*side[j]/side[i] for j in range(n) if i!=j)
            inc = sum(a[j][i]*side[i]/side[j] for j in range(n) if i!=j)
            ratio = sqrt(out/inc)
            if not isfinite(ratio) or ratio<=0:
                raise ArithmeticError("input outside proposal range")
            change = max(change,abs(1-ratio))
            side[i] *= ratio
        s = min(side)
        side = [x/s for x in side]
        if change < 2e-14: break
    return [Q(x).limit_denominator(10**8) for x in side]


def show(q,up=False,places=12):
    k = 10**places
    f = q*k
    u = -((-f.numerator)//f.denominator) if up else f.numerator//f.denominator
    return f"{u//k}.{u%k:0{places}d}"


def run(costs):
    flat = [Q(1)]*len(costs)
    low,cube = certify(costs,flat)
    try:
        side = propose(costs)
        left,right = certify(costs,side)
    except (ArithmeticError,ValueError):
        print("Proposal outside floating-point range; using only cube bounds.")
        side,left,right=flat,low,cube
    if right>cube: side,right=flat,cube
    left = max(left,low)
    if left > right: raise ArithmeticError("inconsistent bounds")
    print("unit-volume cost of a cube:",cube)
    print("trial side ratios:",":".join(map(str,side)))
    print("certified:",show(left), "<= optimum <=",show(right,True))
    if left==right:print("exact optimum:",left)
    return left,right


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("csv_file",nargs="?")
    args=parser.parse_args()
    if args.csv_file:
        try:
            with open(args.csv_file,encoding="utf-8-sig",newline="") as f:
                run([[Q(s.strip()) for s in row] for row in csv.reader(f,strict=True)])
        except (ArithmeticError, OSError, ValueError, csv.Error) as err:
            parser.error(str(err))
    else:
        example = [[1,6,2],[Q(1,2),1,3],[Q(3,2),1,1]]
        if run(example)!=(9,9):raise ArithmeticError("cycle benchmark")
        if certify(example,[Q(21,10),1,1])!=(Q(18133427,2016000),Q(1891,210)):
            raise ArithmeticError("residual benchmark")
        # Separable position cost 2|x|+|y|, optimum 3+sqrt(2).
        a,b=run([[2,1],[2,1]])
        if not 3<=a<=b or not (a-3)**2<=2<=(b-3)**2 or b-a>Q(1,10**10):
            raise ArithmeticError("irrational benchmark")
