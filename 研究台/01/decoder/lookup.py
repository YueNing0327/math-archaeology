"""Translate a certified orbit representative to a user-specified four-bit class."""
from itertools import permutations, product
import argparse
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent


def index():
    reps = json.loads((BASE / 'census.json').read_bytes())['representatives']
    return {tuple(r['concepts']): r for r in reps}


def lookup(concepts, records=None):
    if not isinstance(concepts, list) or not concepts or any(
            not isinstance(h, str) or len(h) != 4 or set(h) - set('01') for h in concepts):
        raise ValueError('need a nonempty list of four-bit words')
    words = sorted(set(concepts))
    records = index() if records is None else records
    sizes = [len({h[:i]+h[i+1:] for h in words}) for i in range(4)]
    for perm in permutations(range(4)):
        for flip in product([0,1], repeat=4):
            image = tuple(sorted(''.join(str(int(h[j]) ^ flip[i])
                                         for i, j in enumerate(perm)) for h in words))
            if image not in records:
                continue

            def back(s):
                b = ['?']*4
                for i, j in enumerate(perm):
                    if s[i] != '?':
                        b[j] = str(int(s[i]) ^ flip[i])
                return ''.join(b)

            record = records[image]
            status = record['status']
            out = {'concepts': words, 'k': 1, 'status': status,
                   'minimum_perfect_k': 0 if len(words) == 1 else (1 if status == 'exact' else 2),
                   'projection_sizes_after_deletion': sizes,
                   'representative': list(image), 'orbit_size': record['size']}
            if status == 'exact':
                out['table'] = {back(t): back(h) for t,h in record['table'].items()}
            elif status == 'gap':
                out['fractional'] = {back(t): {back(h): prob for h,prob in d.items()}
                                     for t,d in record['fractional'].items()}
            elif status == 'dual':
                out['weights'] = {back(r): w for r,w in record['weights'].items()}
            elif status == 'too_many':
                out['weights'] = {r: 1 for r in words[:10]}
            else:
                raise ValueError('invalid census')
            return out
    raise ValueError('unknown orbit')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('concepts', nargs='+')
    args = parser.parse_args()
    try:
        sys.stdout.write(json.dumps(lookup(args.concepts), indent=2) + '\n')
    except ValueError as e:
        parser.error(str(e))
