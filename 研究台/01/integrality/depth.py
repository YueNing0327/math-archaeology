"""Generate erasure-depth gaps and cycle-only perfect families (standard library)."""
import argparse
from arrows import closures, flip, key, validate
import json


def ring(t):
    if t < 2:
        raise ValueError("a ring requires at least two coordinates")
    return ['1'*i+'0'*(t-i) for i in range(t)] + ['0'*i+'1'*(t-i) for i in range(t)]


def gap(n,t):
    if not 2 <= t <= n-2:
        raise ValueError("requires 2 <= t <= n-2")
    p = n-t
    selected = {'0'*p+v:p+i%t for i,v in enumerate(ring(t))}
    for i in range(p):
        selected[flip('0'*n,i)] = i
        selected[flip('1'*n,i)] = i
    return validate([*selected,'1'*n]),selected


def forced(n):
    if n < 4:
        raise ValueError('requires n >= 4')
    if n == 4:
        cycle = '0000 1000 1010 0010 0011 0001 0101 0100'.split()
        root = '1111'
    else:
        cycle = ring(n)
        root = ('01'*n)[:n]
    selected = {x:next(i for i in range(n) if x[i]!=y[i])
                for x,y in zip(cycle,cycle[1:]+cycle[:1])}
    return validate([*selected,root]),selected


def report(n, t=None):
    h,selected = forced(n) if t is None else gap(n,t)
    table = {key(x,i):x for x,i in selected.items()}
    root, = set(h)-selected.keys()
    table['?'*n] = root
    if len(table)!=len(h) or not all(flip(x,i) in h for x,i in selected.items()):
        raise ArithmeticError('assignment is not a full local table')
    return {'n':n,'t':t,'concepts':h,'root':root,'table':table,
            'closures':list(closures(h,selected))}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('--t',type=int,help='first erasure count that blocks perfection; omit for a forced cycle')
    args = p.parse_args()
    try:
        print(json.dumps(report(args.n,args.t),indent=2))
    except ValueError as e:
        p.error(str(e))
