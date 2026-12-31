"""Noncommuting multilinear tests: exact segment costs and sharp tensor-rank barriers.

Input coefficients use one letter per position.  A cut after position j costs
prices[j-1].  All arithmetic in this file is exact.  Python 3.10+.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json
import sys


def require(cond, why):
    if not cond:
        raise ValueError(why)


def natural(x, start=0):
    return type(x) is int and x >= start


def rational(x):
    if type(x) is Q:
        return x
    require(type(x) in (int, str), 'enter integers or rational strings, not floats')
    try:
        return Q(x)
    except (ZeroDivisionError, ValueError) as e:
        raise ValueError(f'invalid rational: {x!r}') from e


def tariff(s, prices):
    if prices is None:
        return [Q(1)] * (s-1)
    require(isinstance(prices, (list, tuple)) and len(prices) == s-1, 'need one price per possible cut')
    out = [rational(c) for c in prices]
    require(min(out, default=0) >= 0, 'nonnegative prices required')
    return out


def cost_floor(order: int, cuts: int) -> int:
    """Smallest sum of internal unfolding ranks given the order and minimum cuts.
    This presumes at least ceil(order / (order-cuts)) letters.
    """
    require(natural(order, 1) and natural(cuts) and cuts < order, 'invalid order/cuts')
    blocks = order - cuts
    q, r = divmod(order, blocks)
    return ((blocks + r) << q) - blocks - 1


def max_cuts(order: int, letters: int, budget: int) -> int | None:
    """Largest minimum cuts under a total rank budget; None = no nonzero tensor."""
    require(natural(order, 1) and natural(letters, 1) and natural(budget), 'invalid order/letters/budget')
    if budget < order-1:
        return None
    lo, hi = 0, order - (order+letters-1)//letters
    while lo < hi:
        mid = (lo+hi+1)//2
        if cost_floor(order,mid) <= budget:
            lo = mid
        else:
            hi = mid-1
    return lo


def profile(chunks):
    """Internal ranks for a product of volume forms on consecutive chunks."""
    p = []
    for i,t in enumerate(chunks):
        require(natural(t,1), 'positive chunk lengths required')
        if i:
            p.append(1)
        p.extend(comb(t,j) for j in range(1,t))
    return p


def layout(caps, letters, prices=None):
    """Worst minimum cost for position-specific upper rank bounds.
    Each reported block t is realized by the determinant on the first t coordinates.
    """
    require(isinstance(caps,(list,tuple)) and all(natural(c,1) for c in caps), 'positive rank bounds required')
    require(natural(letters,1),'positive alphabet size required')
    n = len(caps)+1
    fees = tariff(n, prices)
    prefix = [Q(0)]
    for c in fees:
        prefix.append(prefix[-1]+c)
    best = [(Q(0),0)] + [None]*n
    parent = [0]*(n+1)
    for start in range(n):
        total,k = best[start]
        for length in range(1,min(letters,n-start)+1):
            end = start+length
            if any(comb(length,j)>caps[start+j-1] for j in range(1,length)):
                break
            option = (total+prefix[end-1]-prefix[start],k+length-1)
            if best[end] is None or option > best[end]:
                best[end] = option
                parent[end] = start
    chunks = []
    pos = n
    while pos:
        chunks.append(pos-parent[pos])
        pos = parent[pos]
    chunks.reverse()
    return dict(maximum_cost=str(best[n][0]), cuts_in_witness=best[n][1],
                determinant_chunks=chunks,witness_ranks=profile(chunks))


def add_chunk(vectors, pivoted):
    """Include only rows independent of the previously accepted ones."""
    v = dict(vectors)
    while v:
        i = min(v)
        a = v[i]
        if i not in pivoted:
            pivoted[i] = {j:c/a for j,c in v.items()}
            return True
        for j,c in pivoted[i].items():
            z = v.get(j,Q(0))-a*c
            if z:
                v[j] = z
            else:
                v.pop(j,None)
    return False


def rank(coeff, i):
    rows = defaultdict(dict)
    for word,c in coeff.items():
        rows[word[:i]][word[i:]] = c
    lin = {}
    for row in rows.values():
        add_chunk(row,lin)
    return len(lin)


def slices(vec,k):
    """All coefficient rows after substituting one variable in the next k places."""
    parts = defaultdict(dict)
    for word,coefficient in vec.items():
        row = parts[''.join(sorted(word[:k]))]
        j = word[k:]
        x = row.get(j,Q(0))+coefficient
        if x:
            row[j] = x
        else:
            row.pop(j,None)
    return (row for row in parts.values() if row)


def greedy_runs(coeff,n):
    # Preserve the span over all earlier variables. DO NOT freeze a generic point
    # prematurely: a single specialization could prevent a later long run.
    previous = [coeff]
    runs = []
    while n:
        for k in range(n,0,-1):
            pivots = {}
            trial = [r for v in previous for r in slices(v,k) if add_chunk(r,pivots)]
            if trial:
                runs.append(k)
                previous = trial
                n -= k
                break
        else:
            raise ArithmeticError('nonzero tensor lost during greedy extension')
    return runs


def complement(lengths):
    """Form the blocks separated by *uncut* edges of a segmentation."""
    chunks = [1]
    for i,t in enumerate(lengths):
        if i:
            chunks[-1]+=1
        chunks.extend([1]*(t-1))
    return chunks


def minimize(coeff,n,prices):
    # Prefix row spaces have a filtration by cost. Sorted elimination yields
    # a basis at every cost threshold, not just at the final rank.
    table = [[(Q(0),(),coeff)]]
    for i in range(1,n+1):
        candidates = []
        for j in range(i):
            fee = prices[j-1] if j else Q(0)
            for c,lengths,vec in table[j]:
                candidates.append((c+fee, lengths+(i-j,), i-j, vec))
        candidates.sort(key=lambda e:(e[0],len(e[1]),e[1]))
        pivots = {}
        rows = []
        for c,lengths,k,vec in candidates:
            for v in slices(vec,k):
                if add_chunk(v,pivots):
                    rows.append((c,lengths,v))
        table.append(rows)
    require(len(table[n])==1,'unexpected zero tensor')
    cost,lengths,_ = table[n][0]
    return cost,lengths


def evaluate(coeff, lengths, witness):
    block = [k for k,l in enumerate(lengths) for _ in range(l)]
    total = Q(0)
    for w,c in coeff.items():
        v = Q(c)
        for a,j in zip(w,block):
            v *= Q(witness[j][a])
        total += v
    return total


def make_witness(coeff,letters,lengths):
    at = [k for k,t in enumerate(lengths) for _ in range(t)]
    lookup = {a:i for i,a in enumerate(letters)}
    m = len(letters)
    poly = defaultdict(Q)
    for w,c in coeff.items():
        powers = [0]*(m*len(lengths))
        for j,a in zip(at,w):
            powers[m*j+lookup[a]]+=1
        poly[tuple(powers)] += c
    poly = {k:v for k,v in poly.items() if v}
    if not poly:
        raise ArithmeticError('cost optimizer returned a zero restriction')
    # Greedy positive integer substitution. Every rejected integer costs a
    # factor (X_i - integer), so each block of length t needs <= m+t tickets.
    witness = []
    for t in lengths:
        raw = []
        for a in letters:
            degree = max(k[0] for k in poly)
            for r in range(1,degree+2):
                reduced = defaultdict(Q)
                for k,v in poly.items():
                    reduced[k[1:]] += v*(r**k[0])
                if any(reduced.values()):
                    raw.append(r)
                    poly = {k:v for k,v in reduced.items() if v}
                    break
            else:
                raise ArithmeticError('univariate substitution failed')
        mass = sum(raw)
        if mass>t+m:
            raise ArithmeticError('degree budget exceeded')
        witness.append({a:str(Q(q,mass)) for a,q in zip(letters,raw)})
    value=evaluate(coeff,lengths,witness)
    if not value:
        raise ArithmeticError('witness vanished')
    return witness, str(value)


def grids(abc,t,D):
    """Unisolvent subgrid when D>=m+t; the full positive grid otherwise."""
    m=len(abc)
    total=min(m+t,D)
    for bonds in combinations(range(1,total),m-1):
        portions=[v-u for u,v in zip((0,)+bonds,bonds+(D,))]
        yield dict(zip(abc,portions))


def ticket_solve(coeff,abc,n,D,prices,ranks):
    # Use integer coordinates to avoid normalizing intermediate vectors.
    require(natural(D,len(abc)),'tickets must be an integer >= alphabet size')
    table=[[(Q(0),(),coeff,())]]
    for i in range(1,n+1):
        trial=[]
        for j in range(i):
            for c,lens,row,choice in table[j]:
                trial.append((c+(prices[j-1] if j else 0),lens+(i-j,),row,choice))
        trial.sort(key=lambda e:(e[0],len(e[1]),e[1]))
        rows=[]
        pivots={}
        cap=ranks[i-1] if i<n else 1
        for c,lens,row,choice in trial:
            k=lens[-1]
            for vec in grids(abc,k,D):
                r=defaultdict(Q)
                for w,v in row.items():
                    for letter in w[:k]:
                        v *= vec[letter]
                    r[w[k:]]+=v
                r={w:v for w,v in r.items() if v}
                if add_chunk(r,pivots):
                    rows.append((c,lens,r,choice+(vec,)))
                    if len(rows)==cap:break
            if len(rows)==cap:break
        table.append(rows)
    if not table[n]:
        if D!=len(abc):raise ArithmeticError('one-letter experiments must span')
        return dict(tickets=D,possible=False)
    c,lens,row,choice=table[n][0]
    witness=[{a:str(Q(v,D)) for a,v in pt.items()} for pt in choice]
    value=evaluate(coeff,lens,witness)
    if not value or value*D**n!=row['']:
        raise ArithmeticError('ticketed witness failed')
    return dict(tickets=D,possible=True,cost=str(c),cuts=len(lens)-1,lengths=list(lens),
                counts=list(choice),witness=witness,value=str(value))


def parse(doc):
    require(isinstance(doc,dict) and 'coefficients' in doc and
            not (set(doc)-{'coefficients','alphabet','prices','tickets'}),
            'supply coefficients and optionally alphabet, prices, tickets')
    raw=doc['coefficients']
    require(isinstance(raw,dict) and raw, 'need a nonempty word-to-coefficient map')
    require(all(type(w)==str and w for w in raw), 'all keys must be nonempty words')
    n=len(next(iter(raw)))
    require(all(len(w)==n for w in raw), 'words must have equal length')
    pool=set(''.join(raw))
    alphabet=doc.get('alphabet',''.join(sorted(pool)))
    require(type(alphabet)==str and len(set(alphabet))==len(alphabet) and pool<=set(alphabet),
            'alphabet must list distinct letters covering the input words')
    coeff={w:rational(raw[w]) for w in sorted(raw)}
    coeff={w:v for w,v in coeff.items() if v}
    require(coeff, 'nonzero tensor required')
    return coeff,alphabet,n


def solve(doc):
    coeff,abc,n=parse(doc)
    ranks=[rank(coeff,i) for i in range(1,n)]
    runs=greedy_runs(coeff,n)
    chunks=complement(runs)
    lower=profile(chunks)
    cost,lengths=minimize(coeff,n,[Q(1)]*(n-1))
    cuts=int(cost)
    witness,value=make_witness(coeff,abc,lengths)
    result=dict(order=n,alphabet=abc,ranks=ranks,hidden_floor=sum(ranks),
        cuts=cuts,lengths=list(lengths),witness=witness,value=value,
        min_hidden_for_cuts=cost_floor(n,cuts),sharp_by_order=sum(ranks)==cost_floor(n,cuts),
        max_cuts_from_total=max_cuts(n,len(abc),sum(ranks)),
        cap_test=layout(ranks,len(abc)),greedy_lengths=runs,
        complement_chunks=chunks,chunk_lower_ranks=lower)
    if not (len(ranks)==len(lower) and max(chunks)<=len(abc)
            and all(b<=r for b,r in zip(lower,ranks))
            and cost_floor(n,cuts)<=sum(ranks)
            and cuts<=int(result['cap_test']['maximum_cost'])<=result['max_cuts_from_total']):
        raise ArithmeticError('rank certificate mismatch')
    if 'prices' in doc:
        prices=tariff(n,doc['prices'])
        fee,lens=minimize(coeff,n,prices)
        W,y=make_witness(coeff,abc,lens)
        check=layout(ranks,len(abc),prices)
        if Q(check['maximum_cost'])<fee:
            raise ArithmeticError('cost certificate mismatch')
        result['priced'] = dict(cost=str(fee),lengths=list(lens),witness=W,value=y,cap_test=check)
    if 'tickets' in doc:
        result['ticketed']=ticket_solve(coeff,abc,n,doc['tickets'],tariff(n,doc.get('prices')),ranks)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',type=Path)
    parser.add_argument('--caps',type=int,nargs='+')
    parser.add_argument('--letters',type=int)
    parser.add_argument('--prices',nargs='+')
    parser.add_argument('--order',type=int)
    parser.add_argument('--budget',type=int)
    a=parser.parse_args()
    try:
        if a.input is not None and all(v is None for v in (a.caps,a.letters,a.prices,a.order,a.budget)):
            res=solve(json.loads(a.input.read_bytes()))
        elif a.caps is not None and a.letters is not None and a.input is None and a.order is None and a.budget is None:
            res=layout(a.caps,a.letters,a.prices)
        elif a.order is not None and a.letters is not None and a.budget is not None and not any([a.input,a.caps,a.prices]):
            k=max_cuts(a.order,a.letters,a.budget)
            res=dict(possible=k is not None,maximum_cuts=k)
            if k is not None:res['minimum_budget']=cost_floor(a.order,k)
        else:
            parser.error('give a file, --caps ... --letters m, or --order s --letters m --budget h')
        print(json.dumps(res,indent=2,ensure_ascii=False))
    except (ArithmeticError,ValueError,OSError) as e:
        parser.error(str(e))
if __name__=='__main__':
    main()
