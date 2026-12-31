"""Independent row/column enumeration against arrows.py (no packages required)."""
from collections import Counter
from itertools import combinations, product
from functools import reduce
from operator import or_
import json
import sys
from arrows import search


def require(condition, *info):
    if not condition:
        raise ValueError(info)


def prepare(n):
    """Do not use hypercube adjacency, directions, pair menus or cycle closure."""
    labels = ['?'*n]+['?'*i+b+'?'*(n-i-1) for i in range(n) for b in '01']
    words = [''.join(x) for x in product('01',repeat=n)]
    samples = [''.join(x) for x in product('01?',repeat=n)]
    def includes(x,s):
        return all(y=='?' or y==z for y,z in zip(s,x))
    near = sum(1<<j for j,s in enumerate(samples) if s.count('?')<=1)
    reachable = {x:sum(1<<j for j,s in enumerate(samples) if includes(x,s)) for x in words}
    allowed = [sum(1<<j for j,s in enumerate(samples) if includes(s,m)) for m in labels]
    options = {x:[(i,1<<i,reachable[x]&allowed[i]) for i,m in enumerate(labels)
                  if includes(x,m)] for x in words}

    def enumerate_local(h):
        """Saturation leaves one decision per full sample. Test the actual partial rows."""
        target = reduce(or_,(reachable[x] for x in h))
        local = target & near
        tail = [0]*(len(h)+1)
        for i in reversed(range(len(h))):
            tail[i] = tail[i+1] | reachable[h[i]]
        result = {}
        picked = []
        def visit(i,taken,covered):
            if local & ~(covered | tail[i]):
                return
            if i == len(h):
                result[tuple(picked)] = target & ~covered
                return
            for message,slot,hit in options[h[i]]:
                if not taken & slot:
                    picked.append(message)
                    visit(i+1,taken|slot,covered|hit)
                    picked.pop()
        visit(0,0,0)
        return result
    return words, samples, enumerate_local


def scan(n, h_list=None):
    words, samples, enumerate_local = prepare(n)
    classes, layouts, profiles = Counter(),Counter(),Counter()
    if h_list is None:
        h_list = combinations(words,2*n+1)
    for h in h_list:
        h = tuple(sorted(h))
        expected = enumerate_local(h)
        local = len(expected)
        def verify_layout(_, selected, paths, ok):
            code = tuple(0 if x not in selected else 1+2*selected[x]+int(x[selected[x]]) for x in h)
            require(code in expected, 'extra local layout',h,code)
            failed = expected.pop(code)
            require(ok==(failed==0), 'global status',h,code,paths,failed)
            misses = []
            for c in paths:
                if not c['reached_root']:
                    i = samples.index(c['missed'])
                    require(failed&(1<<i), 'false witness',h,c)
                    misses.append(c['missed'])
            # Every failure must be a sub-sample of at least one reported obstruction.
            while failed:
                idx = (failed&-failed).bit_length()-1
                failed ^= 1<<idx
                s = samples[idx]
                require(any(all(u=='?' or u==v for u,v in zip(s,m)) for m in misses),
                        'unexplained miss',h,s,misses)
            profiles[(len(paths),max((len(c['path']) for c in paths),default=0))]+=1

        r = search(h,exhaustive=True,on_layout=verify_layout)
        require(not expected, 'lost layout', h, expected)
        st = r['visited']
        require(r['complete_counts'] and st['local']==local, 'not exhaustive',h,r)
        require(search(h)['perfect_possible']==r['perfect_possible'],'short search',h)
        layouts.update({k:st[k] for k in ('local','tree','perfect','cyclic_perfect')})
        if not local:
            classes['no_local']+=1
        elif not st['perfect']:
            classes['local_but_no_perfect']+=1
        elif not st['tree']:
            classes['cyclic_only']+=1
        elif st['cyclic_perfect']:
            classes['tree_and_cyclic']+=1
        else:
            classes['tree_only']+=1
    return dict(width=n,classes=sum(classes.values()),classes_by_type=dict(classes),
                layouts=dict(layouts),cycles_and_max_rounds={f'{c}/{d}':v for (c,d),v in profiles.items()})


if __name__=='__main__':
    for bad in [[],['0','1','0'],['000','001','01x','011','100','101','110'],['00','11']]:
        try:
            search(bad)
            raise AssertionError('accepted malformed input')
        except ValueError:
            pass
    examples = [s.split() for s in (
        '0000 0001 0010 0100 0111 1001 1010 1011 1111',
        '0000 0001 0010 0011 0100 0111 1000 1011 1100',
        '0000 0001 0010 0011 0100 0101 1000 1010 1111',
        '0000 0001 0010 0011 0100 0101 0110 1000 1001',
    )]
    special = '00000 00001 00010 00011 00100 00101 00110 00111 01000 10000 11000'.split()
    try:
        search(examples[0],limit=1)
        raise AssertionError('ignored node cap')
    except RuntimeError:
        pass
    report = {'all_classes':[scan(3),scan(4)], 'one_five_axis_class':scan(5,[special]),
              'examples':[search(h,exhaustive=True) for h in [*examples,special]]}
    print(json.dumps(report,indent=2))
