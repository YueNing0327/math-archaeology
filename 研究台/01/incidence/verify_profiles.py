"""Finite proof replay, independent of the search used to generate seeds.
Run 'python verify_profiles.py --limit 16' for a shorter prefix.
SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from collections import Counter
import hashlib
import json
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import triads


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def check_no(d, failed):
    # Reconstruct just the indicated chain; use the literal finite sum, not fast tail counts.
    residual = list(d)
    for _ in range(failed["depth"]):
        need = 2*residual.pop(0)
        require(need <= len(residual), d, failed)
        for i in range(need):
            residual[i] -= 1
        residual = sorted(filter(bool,residual),reverse=True)
    require(residual == failed["residual"],d,failed)
    s = failed["prefix"]
    lhs = 2 * sum(residual[:s])
    rhs = s*(s-1) + sum(min(s,2*x) for x in residual[s:])
    require(1 <= s <= len(residual) and lhs==failed["lhs"] and rhs==failed["rhs"] and lhs>rhs,d,failed)


def check_yes(d, teams):
    # Verify all block pairs directly, in addition to the implementation's vertex-pair test.
    degree = [0]*len(d)
    for index, team in enumerate(teams):
        require(len(team)==len(set(team))==3,d,team)
        x,y,z = team
        for i in team:
            require(type(i)==int and 0<=i<len(d),d,team)
            degree[i] += 1
        for other in teams[:index]:
            require((x in other)+(y in other)+(z in other)<=1,d,team,other)
    require(tuple(degree)==tuple(d),d,degree)


def check(limit, deep=False):
    require(3<=limit<=19)
    seeds = triads.seeds()
    for mass, block in seeds.items():
        for index,(d,teams) in enumerate(block):
            require(len(d)<=19 and all(type(x) is int and x>0 for x in d) and
                    tuple(sorted(d,reverse=True))==d and sum(d)==mass,d)
            check_yes(d,teams)
            for other,_ in block[:index]:
                require(not triads.dominates(other,d) and not triads.dominates(d,other),d,other)
    total = Counter()
    by_size = {}
    proof_seeds = set()
    max_moves = max_depth = 0
    for n in range(3,limit+1):
        counts = Counter(dict(yes=0, early=0, recursive=0, not_divisible=0))
        for row in combinations_with_replacement(range(1,(n-1)//2+1),n):
            if sum(row)%3:
                counts["not_divisible"] += 1
                continue
            d = row[::-1]
            obstruction = triads.obstruction(d)
            if obstruction:
                check_no(d,obstruction)
                counts["recursive" if obstruction["depth"] else "early"] += 1
                max_depth = max(max_depth,obstruction["depth"])
                continue
            for src,rows in seeds.get(sum(d),[]):
                if triads.dominates(src,d):
                    proof_seeds.add(src)
                    require(sum(src)==sum(d) and len(src)<=len(d),d,src)
                    carry = 0
                    for i,x in enumerate(d):
                        carry += (src[i] if i<len(src) else 0) - x
                        require(carry>=0,d,src)
                    if deep:
                        out,moves = triads.balance(src,rows,d)
                        max_moves = max(max_moves,moves)
                        check_yes(d,out)
                    counts["yes"] += 1
                    break
            else:
                raise ValueError(f"uncovered: {d}")
        require(sum(counts.values()) == comb(n + (n-1)//2-1,n),n,counts)
        by_size[n] = dict(counts)
        total.update(counts)
    require(len(proof_seeds)==sum(len(d)<=limit for block in seeds.values() for d,_ in block),limit)
    return dict(verified=True,limit=limit,positive_profiles=sum(total.values()),
                divisible=sum(total.values())-total["not_divisible"],counts=dict(total),
                by_size=by_size,used_seeds=len(proof_seeds),max_depth=max_depth,
                max_moves=max_moves if deep else None,all_teams_reconstructed=deep,
                seed_sha256=hashlib.sha256(triads.SEEDS.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=19)
    parser.add_argument("--deep",action="store_true",help="also rebuild and rescan every feasible schedule")
    args = parser.parse_args()
    print(json.dumps(check(args.limit,args.deep),indent=2))
