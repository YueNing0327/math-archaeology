#!/usr/bin/env python3
"""Exact ticket budgets on the shared tower from SharpGame.lean and Lottery.lean."""
import argparse
import json
from fractions import Fraction
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def strategy(m, mode):
    """Return integer multiplicities; weighted mode may use fewer outcomes."""
    if type(m) is not int or m < 1:
        raise ValueError("choose at least one ticket or outcome")
    if mode not in ("equal","weighted"):
        raise ValueError("mode must be equal or weighted")
    count=m if mode=="equal" else min(m,20)
    q,r=divmod(count,20)
    return [q+(i<r) for i in range(20) if q+(i<r)>0]

def get_family(n):
    if type(n) is not int or not 4<=n<=256:
        raise ValueError("explicit table export requires 4 <= n <= 256")
    spec=spec_from_file_location("desk_shared_game",ROOT.parent/"shared/verify.py")
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.family(n)

def agrees(partial,word):
    return len(partial)==len(word) and all(s=="?" or s==b for s,b in zip(partial,word))

def advise(n, m, mode="equal", sample=None, export=False, *, family=None):
    if type(n) is not int or n<4:
        raise ValueError("n must be at least four")
    counts=strategy(m,mode)
    total=sum(counts)
    guarantee=Fraction(total-max(counts),total)
    result={"dimension":n,"class_size":2*n+1,"mode":mode,"budget":m,
            "used_tables":len(counts),"worst_hit_rate":str(guarantee),
            "probabilities":[str(Fraction(k,total)) for k in counts]}
    if mode=="equal":
        result.update({"ticket_multiplicities":counts,"guaranteed_hits":total-max(counts)})
    if not (export or sample is not None):
        return result
    family=get_family(n) if family is None else family
    tables=family["uniform_tables"][:len(counts)]
    if export:
        result.update({"concepts":family["H"],"tables":tables})
    if sample is None:
        return result
    if (not isinstance(sample,str) or len(sample)!=n or set(sample)-set("01?") or
            not any(agrees(sample,h) for h in family["H"])):
        raise ValueError("this partial 0/1/? sample is not realized by the indicated family")
    choices=[]
    successes=0
    for count,table in zip(counts,tables):
        entry=next(({"key":k,"decoded":h} for k,h in table.items()
                    if agrees(k,sample) and agrees(sample,h)),None)
        choices.append(entry)
        if entry is not None:successes+=count
    hit=Fraction(successes,total)
    if hit<guarantee:raise ArithmeticError("a ticket violates the proven guarantee")
    result.update({"sample":sample,"sample_hit_rate":str(hit),"choices":choices})
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,help="number of coordinates, at least four")
    p.add_argument("m",type=int,help="positive number of tickets or maximum outcomes")
    p.add_argument("--mode",choices=("equal","weighted"),default="equal",
                   help="exactly m equal tickets, or at most m outcomes of arbitrary weights")
    p.add_argument("--sample",help="optional realized partial word, e.g. 01?1 (n=4)")
    p.add_argument("--export",action="store_true",help="also print the concepts and decoding tables")
    a=p.parse_args()
    try:print(json.dumps(advise(a.n,a.m,a.mode,a.sample,a.export),indent=2))
    except ValueError as exc:p.error(str(exc))
