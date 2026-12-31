"""Independent small exact oracle: enumerate collections of used cliques, NOT row placements."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from incidence import repair, residual, verify_plan
from triads import realize


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def brute(n, k, bans):
    """Enumerate every collection of legal non-singleton cores sharing no pair."""
    cores = []
    for j in range(2, min(k,n)+1):
        for group in combinations(range(n), j):
            edges = set(combinations(group,2))
            if not edges.intersection(bans):
                cores.append((group,edges))
    scores = {}
    def walk(pos, usage, occupied, saved):
        key = tuple(usage)
        scores[key] = max(saved, scores.get(key,0))
        for j in range(pos,len(cores)):
            members, edges = cores[j]
            if occupied.isdisjoint(edges):
                update = list(usage)
                for i in members:
                    update[i] += 1
                walk(j+1, update, occupied|edges, saved+len(members)-1)
    walk(0, [0]*n, set(), 0)
    def optimum(d):
        best = max(saved for incidence,saved in scores.items()
                   if all(x<=cap for x,cap in zip(incidence,d)))
        return sum(d)-best
    return optimum


def external_check(d,k,bans,out):
    """Expand every substitute and count all pairs independently for small cases."""
    counts, edges = Counter(),set()
    fresh = len(d)
    for entry in out["plan"]:
        for _ in range(entry["repeat"]):
            row = list(entry["members"])
            while len(row)<k:
                row.append(fresh)
                fresh += 1
            require(len(set(row))==len(row)==k,d,k,bans)
            for pair in combinations(sorted(row),2):
                require(pair not in edges and pair not in bans,d,k,bans,pair)
                edges.add(pair)
            counts.update(row)
    require([counts[i] for i in range(len(d))]==list(d), d,k,bans)
    require(fresh-len(d)==out["extras"][1],d,k,bans)
    require(all(counts[i]==1 for i in range(len(d),fresh)),d,k,bans)


def main():
    cases = 0
    stops = 0
    for n in (3,4,5):
        pairs = list(combinations(range(n),2))
        masks = range(1<<len(pairs)) if n<5 else [0,1,213,385,607]
        for mask in masks:
            bans = {e for i,e in enumerate(pairs) if mask>>i&1}
            for k in (2,3,4):
                opt = brute(n,k,bans)
                for d in product(range(4),repeat=n):
                    m = opt(d)
                    exact = repair(d,k,bans)
                    require(exact["groups"]==[m,m] and exact["exact"], d,k,bans,exact,m)
                    require(exact["without_extra"]==("yes" if sum(d)==k*m else "no"),d,k,bans)
                    external_check(d,k,bans,exact)
                    if exact["steps"]:
                        quick = repair(d,k,bans,budget=0)
                        require(not quick["exact"] and quick["groups"][0]<=m<=quick["groups"][1],quick)
                        require(quick["stopped"]=="budget",quick)
                        stops += 1
                    cases += 1

    a = (3,3,3,1,1,1,1,1,1)
    b = (4,2,2,2,1,1,1,1,1)
    c = (4,4,4,3,3,3,3,2,1)
    e = (5,3,3,3,3,2,1,1,1,1,1)
    require(sum(a)==sum(b)==15 and sum(x*x for x in a)==sum(x*x for x in b)==33)
    require(repair(a)["extras"]==[3,3] and repair(b)["extras"]==[0,0])
    require(repair(a)["bounds"]["shadow"]["groups"]==5)
    require(repair(c)["bounds"]["shadow"]["groups"]==10 and repair(c)["bounds"]["pair"]["groups"]==9)
    require(realize(e)["obstruction"]["depth"]==1 and repair(e)["extras"]==[3,3])
    for h in range(3,40):
        require(repair([h]*3+[1]*(3*h-3),budget=0)["extras"]==[3*h-6]*2,h)
    require(realize([0]*14)["status"]=="yes")
    require(repair([0]*14)["groups"]==[0,0])
    require(repair([10**60]*4,k=4,forbidden=[(0,1)],budget=0)["groups"]==[4*10**60-5]*2)
    example = [[0,1,2,3,4],[0,1,2,5,6],[0,1,3,5,7],[0,2,3,5,8]]
    require(residual(9,example,[0,1],[7])=={"loads":[0,0,2,1,1,1,1,0,0],
                                         "triples":[[2,3,4],[2,5,6]]})
    rejected = [
        lambda: repair([True]),lambda: repair([1,2],k=1),lambda: repair([1],forbidden=[(0,0)]),
        lambda: residual(9,example+[[0,1,2,3,6]],[0,1]),
        lambda: residual(9,example,[0,1],[0]),lambda: realize([-1,2,3]),
        lambda: verify_plan([2,2], [{"members":[0,1],"repeat":2}]),
    ]
    for fn in rejected:
        try:
            fn()
        except ValueError:
            continue
        raise ValueError("invalid case not rejected")
    print(json.dumps(dict(passed=True, oracle_cases=cases, limited_intervals=stops,
                          malformed=len(rejected), family_checks=37),indent=2))


if __name__=="__main__":
    main()
