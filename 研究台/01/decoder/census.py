"""Generate a compact certificate for all nonempty classes on four positions."""
import argparse
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path

from decoder import Problem, read_input
from margin import certificate


def representatives():
    # Bitwise flips and permutations of coordinates act on classes.
    symmetries = [[sum((((x^a) >> p) & 1) << j for j, p in enumerate(perm))
                   for x in range(16)]
                  for a in range(16) for perm in permutations(range(4))]
    seen = set()
    for m in range(1, 17):
        for cls in combinations(range(16), m):
            if sum(1 << i for i in cls) in seen:
                continue
            orbit = {sum(1 << sym[i] for i in cls) for sym in symmetries}
            seen.update(orbit)
            yield [format(i, '04b') for i in cls], len(orbit)


def generate():
    counts = Counter()
    reps = []
    for h, size in representatives():
        record = {'concepts': h, 'size': size}
        if len(h) > 9:
            record.update(status='too_many')
        else:
            p = Problem(*read_input({'concepts': h, 'k': 1}), 250000)
            path = p.search(perfect_only=True)
            if path is not None:
                record.update(status='exact', table=p.render(path)['table'])
            else:
                c = certificate(p)
                if c['fractional_feasible']:
                    record.update(status='gap', fractional=c['table'])
                else:
                    record.update(status='dual', weights=c['dual_frequencies'])
        reps.append(record)
        counts[record['status']] += size
    return {'counts': dict(counts), 'representatives': reps}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-o', '--output', type=Path, required=True)
    out = ap.parse_args().output
    report = generate()
    out.write_text(json.dumps(report, separators=(',', ':')) + '\n',
                   encoding='utf-8', newline='\n')
    print(json.dumps(report['counts']))
