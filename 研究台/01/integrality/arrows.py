"""One retained literal, saturated binary classes. Python 3.10+, standard library.
Run: python arrows.py 0000 0001 0010 0100 0111 1001 1010 1011 1111 --all
"""
import argparse
import json
from itertools import product
from pathlib import Path


def validate(words):
    h = tuple(sorted(words))
    if not h or any(not isinstance(x, str) for x in h):
        raise ValueError("provide a nonempty list of fixed-width binary strings")
    n = len(h[0])
    if n < 1 or len(h) != 2*n+1 or len(set(h)) != len(h):
        raise ValueError("requires exactly 2n+1 distinct words of length n")
    if any(len(x) != n or set(x)-{'0','1'} for x in h):
        raise ValueError("invalid binary word")
    return h


def flip(x, i):
    return x[:i] + ('1' if x[i] == '0' else '0') + x[i+1:]


def key(x, i):
    return ''.join(c if j == i else '?' for j,c in enumerate(x))


def cycles(out):
    """Cycles in a finite directed graph where omitted sources have no successor."""
    seen = set()
    for start in out:
        path = []
        at = {}
        x = start
        while x in out and x not in seen:
            at[x] = len(path)
            path.append(x)
            seen.add(x)
            x = out[x]
        if x in at:
            yield path[at[x]:]


def closures(h, selected):
    """One entry per directed cycle; a rootless final entry is a missed sample."""
    root, = set(h)-selected.keys()
    out = {x: flip(x, i) for x,i in selected.items()}
    for cycle in cycles(out):
        anchor = cycle[0]
        erased = {selected[x] for x in cycle}
        traces = []
        while True:
            mask = ''.join('?' if i in erased else c for i,c in enumerate(anchor))
            traces.append(mask)
            inside = [x for x in h if all(i in erased or c==x[i] for i,c in enumerate(anchor))]
            if root in inside:
                yield {'cycle':cycle, 'path':traces, 'reached_root':True}
                break
            new = {selected[x] for x in inside} - erased
            if not new:
                yield {'cycle':cycle, 'path':traces, 'reached_root':False, 'missed':mask}
                break
            erased.update(new)


def menus(h):
    """One disjoint-pair option per orientation of two different edges."""
    for i in range(len(h[0])):
        edges = [(x,flip(x,i)) for x in h if x[i]=='0' and flip(x,i) in h]
        yield [(a,d) for (a,b),(c,d) in product(edges,repeat=2) if a != c]


def search(words, *, exhaustive=False, on_layout=None, limit=None):
    """Non-exhaustive success is a witness, never an exact count. Failure is exhaustive.
    Passing a positive node limit raises RuntimeError if exceeded: no false negatives.
    """
    h = validate(words)
    n = len(h[0])
    pairs = tuple(menus(h))
    stats = {'nodes':0, 'dead_ends':0, 'local':0, 'perfect':0, 'tree':0, 'cyclic_perfect':0}
    selected = {}
    witnesses = {}

    def visit(remaining):
        stats['nodes'] += 1
        if limit is not None and stats['nodes'] > limit:
            raise RuntimeError("node limit exceeded; no decision made")
        if not remaining:
            stats['local'] += 1
            root, = set(h)-selected.keys()
            paths = list(closures(h,selected))
            ok = all(c['reached_root'] for c in paths)
            name = ('tree' if not paths else 'cyclic_perfect') if ok else 'local_only'
            if ok:
                stats['perfect'] += 1
                stats[name] += 1
            if name not in witnesses:
                table = {key(x,i):x for x,i in selected.items()}
                table['?'*n] = root
                witnesses[name] = {'table':table, 'root':root, 'closures':paths}
            if on_layout:
                on_layout(h,dict(selected),paths,ok)
            return ok and not exhaustive

        choices, i = min(
            (([p for p in pairs[j] if p[0] not in selected and p[1] not in selected],j)
             for j in remaining), key=lambda x:(len(x[0]),x[1]))
        if not choices:
            stats['dead_ends'] += 1
            if 'blocked' not in witnesses:
                witnesses['blocked'] = {'sources':{key(x,c):x for x,c in selected.items()},
                                        'empty_axis':i+1}
        for x,y in choices:
            selected[x] = selected[y] = i
            if visit(remaining - {i}):
                return True
            del selected[x], selected[y]
        return False

    stopped = visit(set(range(n)))
    return {'concepts':h, 'perfect_possible':bool(stats['perfect']), 'complete_counts':not stopped,
            'pair_counts':[len(p) for p in pairs], 'visited':stats, 'witnesses':witnesses}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("words",nargs='+')
    p.add_argument("--all",action="store_true",help="count all local and global layouts")
    p.add_argument("--limit",type=int,help="abort without decision beyond this many search nodes")
    p.add_argument("-o","--output",type=Path)
    args = p.parse_args()
    try:
        result = search(args.words,exhaustive=args.all,limit=args.limit)
    except (RuntimeError,ValueError) as e:
        p.error(str(e))
    text = json.dumps(result,indent=2)
    if args.output:
        args.output.write_text(text+'\n',encoding='utf-8')
    else:
        print(text)
