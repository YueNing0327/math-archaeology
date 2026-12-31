"""Audit finite binary data; no population or generalization claims."""
import csv, math, json, argparse
from collections import defaultdict, Counter

def audit(rows, keys, target, excluded=None, exception=None):
    if not rows or not keys or target in keys:
        raise ValueError("Need nonempty data and keys distinct from target")
    groups = defaultdict(list)
    for i, row in enumerate(rows, 1):
        def bit(name):
            if name is None: return 0
            if row[name] not in ("0","1"): raise ValueError(f"row {i}: {name} must be 0 or 1")
            return int(row[name])
        key = tuple(row[k] for k in keys)
        groups[key].append((i, bit(target), bit(excluded), bit(exception)))
    n = len(rows)
    entropy = errors = t = d = 0
    conflicts, violations = [], []
    for group in groups.values():
        counts = Counter(x[1] for x in group)
        entropy += sum(c*math.log(len(group)/c) for c in counts.values())
        errors += min(counts[0],counts[1])
        t += sum(x[2] for x in group)
        d += sum(x[3] for x in group)
        if len(counts)>1:
            conflicts.append([group[0][0], next(x[0] for x in group if x[1]!=group[0][1])])
        if len({x[2] for x in group})>1:
            violations.append(["T not determined",group[0][0]])
        if len({x[1] for x in group if not x[2] and not x[3]})>1:
            violations.append(["E not determined outside T,D",group[0][0]])
    # Minimize 1/r + P(D) log r over r >= 1; take infimum if d=0.
    bound = t/n + (d/n*(1+math.log(n/d)) if d else 0)
    return dict(rows=n, groups=len(groups), conditional_bits=entropy/n/math.log(2),
                min_errors=errors, max_accuracy=(n-errors)/n, conflict_examples=conflicts[:10],
                premise_failures=violations[:10], gln_bound_bits=None if violations else bound/math.log(2))

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv")
    parser.add_argument("--keys",nargs="+",required=True)
    parser.add_argument("--target",required=True)
    parser.add_argument("--excluded")
    parser.add_argument("--exception")
    a=parser.parse_args()
    with open(a.csv, encoding="utf-8-sig",newline="") as file:
        print(json.dumps(audit(list(csv.DictReader(file)),a.keys,a.target,a.excluded,a.exception),indent=2))
