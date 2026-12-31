"""Exact rational max-min fractional load and a matching local-capacity test."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from decoder import Limit, Problem, bits, fractional_certificate, read_input


def simplex(a, c, pivot_limit):
    """Maximise c*x under A*x <= b, x>=0; rows of a are [A|b], b>=0.

    Slack basis, Bland's rule and fraction-free dictionary pivots. Return
    common-denominator primal and dual variables. Output rechecked below.
    """
    den = 1
    n, m = len(a), len(c)
    a.append([-z for z in c] + [0])
    basic, nonbasic = list(range(m, m+n)), list(range(m))
    for count in range(pivot_limit + 1):
        col = min((j for j, x in enumerate(a[n][:-1]) if x < 0),
                  key=lambda j: nonbasic[j], default=None)
        if col is None:
            primal = dict(zip(basic, (r[-1] for r in a)))
            dual = dict(zip(nonbasic, a[n]))
            return a[n][-1], den, primal, dual, count
        if count == pivot_limit:
            break
        row = None
        for i, line in enumerate(a[:-1]):
            if line[col] <= 0:
                continue
            if row is None or (line[-1]*a[row][col], basic[i]) < (a[row][-1]*line[col], basic[row]):
                row = i
        if row is None:
            raise ArithmeticError('unexpected unbounded problem')
        basic[row], nonbasic[col] = nonbasic[col], basic[row]
        pivotrow = a[row]
        p = pivotrow[col]
        for i, line in enumerate(a):
            if i == row:
                continue
            q = line[col]
            if q:
                a[i] = [(p*x - q*y)//den for x, y in zip(line, pivotrow)]
                a[i][col] = -q
            elif p != den:
                a[i] = [p*x//den for x in line]
        pivotrow[col] = den
        den = p
    raise Limit('simplex pivot limit reached')


def certificate(p, pivot_limit=10000):
    # x(T,h) is the mass on an output for a key. Add objective variable t
    # and enforce total load on each row >= t. Unused mass can be filled.
    variables = [(j, mask, h) for j, g in enumerate(p.by_key) for mask, h in g.items()]
    m = len(variables) + 1
    if m * (len(p.keys) + len(p.rows)) > 400000:
        raise Limit('more than 400000 LP entries')
    a = [[int(k == j) for k, _, _ in variables] + [0, 1] for j in range(len(p.keys))]
    a += [[-int(mask >> i & 1) for _, mask, _ in variables] + [1, 0]
          for i in range(len(p.rows))]
    z, den, sol, dual, count = simplex(a, [0]*(m-1)+[1], pivot_limit)
    val = Fraction(z, den)
    table = {k: {} for k in p.keys}
    for i, (j, _, value) in enumerate(variables):
        if sol.get(i):
            table[p.keys[j]][value] = str(Fraction(sol[i], den))
    for key, dist in table.items():
        rest = Fraction(1) - sum(map(Fraction, dist.values()))
        if rest:
            if rest < 0:
                raise ArithmeticError('invalid primal')
            v = key.replace('?', '0')
            dist[v] = str(rest + Fraction(dist.get(v, 0)))
    f = fractional_certificate(p.rows, p.keys, table)
    if Fraction(f['minimum_load']) != val:
        raise ArithmeticError('primal value differs from objective')
    # Dual row multipliers, scaled to nonnegative integer frequencies. Direct
    # recomputation from legal key-output services checks the upper bound.
    w = [dual.get(m + len(p.keys) + i, 0) for i in range(len(p.rows))]
    caps = {k: max(sum(w[i] for i in bits(mask)) for mask in g)
            for k, g in zip(p.keys, p.by_key)}
    if min(w) < 0 or sum(w) != den or sum(caps.values()) != z:
        raise ArithmeticError('dual value differs from objective')
    return {'max_min_load': str(val), 'fractional_feasible': val >= 1,
            'pivots': count, 'table': table,
            'dual_frequencies': {r: x for r, x in zip(p.rows, w) if x},
            'dual_capacities': caps}


def analyse(data, include_empty=False, pivot_limit=10000):
    rows, _, k = read_input(data)
    if not include_empty:
        rows = [r for r in rows if r.count('?') != len(r)]
    if not rows:
        raise ValueError('no nonempty observations; use --include-empty')
    p = Problem(rows, [1] * len(rows), k, 10000)
    return {'include_empty': include_empty, 'rows': len(rows), 'k': k,
            **certificate(p, pivot_limit)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path)
    ap.add_argument('-o', '--output', type=Path)
    ap.add_argument('--include-empty', action='store_true')
    ap.add_argument('--pivots', type=int, default=10000)
    args = ap.parse_args()
    try:
        data = json.loads(args.input.read_text(encoding='utf-8-sig'))
        out = analyse(data, args.include_empty, args.pivots)
    except (ValueError, OSError, RecursionError) as e:
        ap.error(str(e))
    s = json.dumps(out, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        args.output.write_text(s, encoding='utf-8', newline='\n')
    else:
        sys.stdout.write(s)


if __name__ == '__main__':
    main()
