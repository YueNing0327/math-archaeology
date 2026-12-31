"""Optional witness discovery. Only verified schedules enter the seed table.
The generator is NOT trusted by verify_profiles.py. No writes unless --output is supplied.
SPDX-License-Identifier: Apache-2.0.
"""
import argparse
import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from triads import check_teams, obstruction, dominates

def witness(d, limit):
    n = len(d)
    count = 0
    def solve(d, blocked):
        nonlocal count
        count += 1
        if count > limit:
            raise TimeoutError
        if sum(d)==0:
            return ()
        available = {i:[j for j in range(n) if d[j] and not blocked[i]>>j&1]
                     for i in range(n) if d[i]}
        if any(2*d[i]>len(available[i]) for i in available):
            return None
        p = max(available, key=lambda i:(2*d[i]-len(available[i]),d[i]))
        def partitions(pool,need,prefix):
            if need==0:
                yield prefix
                return
            if len(pool)<2*need:
                return
            a, *tail = pool
            order = sorted(range(len(tail)), key=lambda j: d[tail[j]])
            for j in order:
                b = tail[j]
                if not blocked[a]>>b&1:
                    yield from partitions(tail[:j]+tail[j+1:],need-1,prefix+((p,a,b),))
            if 2*d[a] < len(available[a]):
                yield from partitions(tail,need,prefix)

        pool = sorted(available[p], key=lambda i:(len(available[i])-2*d[i],-d[i]))
        for part in partitions(pool,d[p],()):
            rem, new = list(d), list(blocked)
            for row in part:
                mask = sum(1<<i for i in row)
                for i in row:
                    rem[i] -= 1
                    new[i] |= mask
            result = solve(rem,new)
            if result is not None:
                return part+result
        return None
    return solve(d, [1<<i for i in range(n)])


def profiles(n):
    for loads in combinations_with_replacement(range(1,(n-1)//2+1), n):
        if sum(loads)%3==0:
            yield loads[::-1]


def edge_search(d,seed,limit=5000,swaps=0):
    rng=random.Random(seed)
    residual=[2*x for x in d]
    G=[0]*len(d)
    while max(residual):
        i=max(range(len(d)),key=lambda i:(residual[i],rng.random()))
        pool=[j for j,u in enumerate(residual) if u and j!=i]
        if len(pool)<residual[i]:return None
        pool.sort(key=lambda j:(-residual[j],rng.random()))
        for j in pool[:residual[i]]:
            G[i]|=1<<j;G[j]|=1<<i
            residual[j]-=1
        residual[i]=0
    pairs=[(i,j) for i,j in combinations(range(len(d)),2) if G[i]>>j&1]
    for _ in range(swaps):
        i,j=rng.sample(range(len(pairs)),2)
        x,y=pairs[i]
        u,v=pairs[j]
        if rng.getrandbits(1):u,v=v,u
        if len({x,y,u,v})!=4 or G[x]>>u&1 or G[y]>>v&1:continue
        pairs[i],pairs[j]=(x,u),(y,v)
        G[x]^=(1<<y)|(1<<u)
        G[y]^=(1<<x)|(1<<v)
        G[u]^=(1<<v)|(1<<x)
        G[v]^=(1<<u)|(1<<y)
    N=0
    def solve(g):
        nonlocal N
        N+=1
        if N>limit:raise TimeoutError
        if not any(g):return ()
        best=999
        for i,a in enumerate(g):
            edges=a & ~((2<<i)-1)
            while edges:
                p=edges&-edges
                edges-=p
                j=p.bit_length()-1
                cnt=(a&g[j]).bit_count()
                if cnt==0:return None
                if cnt<best:
                    best=cnt
                    u,v,pool=i,j,a&g[j]
        inds=[z for z in range(len(d)) if pool>>z&1]
        rng.shuffle(inds)
        for z in inds:
            out=list(g)
            out[u]^=(1<<v)|(1<<z)
            out[v]^=(1<<u)|(1<<z)
            out[z]^=(1<<v)|(1<<u)
            w=solve(out)
            if w is not None:return ((u,v,z),)+w
        return None
    try:
        return solve(G)
    except TimeoutError:return None


def frontier(n):
    groups={}
    for i in range(3,n+1):
        for d in profiles(i):
            if obstruction(d):continue
            row=groups.setdefault(sum(d)//3,[])
            if any(dominates(a,d) for a in row):continue
            row[:]=[a for a in row if not dominates(d,a)]
            row.append(d)
    return groups


def make_witness(d):
    try:
        w=witness(d,300)
        if w:return w
    except TimeoutError:pass
    for seed in range(12):
        w=edge_search(d,seed,1200,500 if seed else 0)
        if w:return w
    return ()


def generate(n):
    for rows in frontier(n).values():
        for d in rows:
            teams = make_witness(d)
            if not teams:
                raise RuntimeError(f"missing witness, not a refutation: {d}")
            check_teams(d,teams)
            yield json.dumps((d,teams),separators=(",",":"))+"\n"


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,help="new file (must not exist)")
    args = parser.parse_args()
    raw = "".join(generate(19)).encode("utf8")
    if args.output is not None:
        with args.output.open("xb") as f:
            f.write(raw)
    else:
        stored = Path(__file__).with_name("seeds19.jsonl").read_bytes().replace(b"\r\n",b"\n")
        print(json.dumps(dict(seed_count=raw.count(b"\n"),same_after_lf_normalization=stored==raw)))
