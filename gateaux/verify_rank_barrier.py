"""How many linear measurements recover all normalized signed sums?
All matrix inequalities are rational. Python 3.10+, local helpers only.
"""
from fractions import Fraction as Q
from itertools import product
from importlib import import_module
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_sample_count import table, upper, root, form, decimal, require
deletion = import_module("verify_deletion")
ANCHORS = (2,15,34,53,73,94,113,126)


def invisible_bound(qplus):
    # Inversion reverses positive-definite order, so G^{-1} <= qplus.
    n=len(qplus)
    require(n==8)
    cases=[(form(qplus, (1,)+s), (1,)+s) for s in product((1,-1),repeat=n-1)]
    qmax,s=max(cases)
    radius_lower=1/root(qmax)
    print("Sign cases:",len(cases),"; largest upper quadratic at",s)
    print("Minimum Hilbert norm on l1 sphere >=",decimal(radius_lower))
    return radius_lower


def main():
    nodes=deletion.WITNESSES[0][0]
    print("One-deletion example, x numerators (denominator 10^6):",nodes)
    low,eta=deletion.gram_bounds(nodes)
    qplus=deletion.shift_inverse(low,-len(nodes)*eta)
    require(invisible_bound(qplus)>Q(1248,10**6))
    nodes=(0,11,31,53,75,98,118,128)
    print("Grid example, x = 1 + i/128:",nodes)
    require(invisible_bound(table(nodes)[1])>Q(1268,10**6))
    print("Eight measurements, x = 1 + i/128:",ANCHORS)
    qplus=table(ANCHORS)[1]
    synthesis_squared=sum(sum(map(abs,row)) for row in qplus)
    require(synthesis_squared<10**6)
    print("Squared synthesis constant from l-infinity <=",decimal(synthesis_squared,True))
    error=upper(ANCHORS)
    require(error<Q(821,10**6))
    print("Uniform projection error <=",decimal(error,True))
    print("At tolerance 0.001, deterministic linear measurements needed: exactly 8.")


if __name__=="__main__":
    main()
