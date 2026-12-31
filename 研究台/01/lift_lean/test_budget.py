"""Exhaustive small-dimension tests of the published Python budget calculator."""
import json
import sys
from pathlib import Path
from fractions import Fraction
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent))
from budget import advise,get_family

def require(ok,reason):
    if not ok:raise AssertionError(reason)

def patterns(h,k=None):
    return {''.join(p) for p in product(*[(v,'?') if k is None or k[i]=='?' else (v,)
                                           for i,v in enumerate(h)])}

def validate(n):
    f=get_family(n)
    words=f["H"]
    actual=set().union(*(patterns(h) for h in words))
    require(len(actual)==(69+12*(n-4))*2**(n-4),"size")
    losses=[]
    seen=set()
    for tbl in f["uniform_tables"]:
        won=set()
        for k,h in tbl.items():
            require(sum(c!='?' for c in k)<=1 and len(h)==len(k)==n and
                    set(h)<=set('01') and all(a in ('?',b) for a,b in zip(k,h)), "output")
            won.update(patterns(h,k))
        fail=actual-won
        require(fail and not seen&fail,"empty or overlapping misses")
        losses.append(fail)
        seen|=fail
    budgets=list(range(1,102))+[127,257,10**60+1]
    tests=0
    for m in budgets:
        for mode in ["equal","weighted"]:
            entry=advise(n,m,mode,export=True,family=f)
            p=list(map(Fraction,entry["probabilities"]))
            require(sum(p)==1 and all(z>0 for z in p),"distribution")
            require(entry["tables"]==f["uniform_tables"][:len(p)] and len(p)<=m,"table selection")
            if mode=="equal":
                require([m*z for z in p]==entry["ticket_multiplicities"],"multiplicities")
                require(entry["guaranteed_hits"]==19*m//20, "integral upper")
                optimum=Fraction(19*m//20,m)
            else:
                optimum=1-Fraction(1,min(20,m))
            # The twenty nonempty disjoint loss sets partition all nonperfect rows.
            # Taking a maximum over them is an exhaustive test, not a sample.
            require(1-max(p)==optimum==Fraction(entry["worst_hit_rate"]),"guarantee")
            tests+=1
    # Independently check the row/encoder API on the entire 4- and 5-coordinate closures.
    rows_checked=0
    if n<=5:
        for s in sorted(actual):
            for mode,m in [("equal",21),("weighted",7),("weighted",30)]:
                got=advise(n,m,mode,s,family=f)
                prob=Fraction(0)
                for i,(weight,choice) in enumerate(zip(got["probabilities"],got["choices"])):
                    require((choice is None)==(s in losses[i]),"per-ticket decision")
                    if choice is None:continue
                    k,h=choice["key"],choice["decoded"]
                    require(f["uniform_tables"][i][k]==h and s in patterns(h,k),"bad key")
                    prob+=Fraction(weight)
                require(prob==Fraction(got["sample_hit_rate"]),"row success")
                rows_checked+=1
    return {"dimension":n,"distinct_rows":len(actual),"budget_checks":tests,"row_API_checks":rows_checked}

def main():
    cases=[(3,7),(4,0),(4,1,"invalid"),(4,1,"equal","101"),(4,3,"weighted","1100"),
           (4,1,"equal","10*1"),(4,True),(257,8,"equal",None,True)]
    for args in cases:
        try:advise(*args)
        except ValueError:pass
        else:raise AssertionError(("invalid input accepted",args))
    print(json.dumps({"invalid_rejected":len(cases),"families":[validate(n) for n in range(4,11)]},indent=2))
if __name__=="__main__":
    main()
