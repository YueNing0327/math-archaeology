"""Independent checks. Does not import decoder, margin or census. Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb
import argparse
import hashlib
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
M01_SHA256 = '3931c66d3d797271b594efdbc1253c3a964d8135934fa71a35920e2fda72ed8c'


def check(value, msg='invalid certificate'):
    if not value:
        raise ValueError(msg)


def read(file):
    return json.loads(Path(file).read_text(encoding='utf-8-sig'))


def words(n):
    return [''.join(p) for p in product('01', repeat=n)]


def down(s):
    return (''.join(t) for t in product(*['?' if b == '?' else b + '?' for b in s]))


def sub(t, s):
    return len(t) == len(s) and all(t[i] in ('?', s[i]) for i in range(len(t)))


def expand(data):
    source = data.get('concepts', data.get('rows'))
    check(source and len(source[0]) <= 12, 'standalone verifier supports at most twelve positions')
    if 'concepts' in data:
        return {s: 1 for h in data['concepts'] for s in down(h)}
    a = Counter()
    for s, w in zip(data['rows'], data.get('weights', [1]*len(data['rows'])), strict=True):
        a[s] += w
    return dict(a)


def allowed(rows, k):
    keys = sorted({a for s in rows for a in down(s) if len(a)-a.count('?') <= k})
    check(len(keys) * len(rows) * (1 << len(keys[0])) <= 15000000,
          'too many exhaustive validation pairs')
    return keys


def valid_table(keys, table):
    for t, h in table.items():
        check(t in keys and set(h) <= {'0','1'} and sub(t, h))


def load_vector(rows, keys, dist):
    check(set(dist) == set(keys))
    loads = Counter()
    for t, d in dist.items():
        check(sum(map(Fraction, d.values())) == 1)
        for h, prob in d.items():
            p = Fraction(prob)
            check(p >= 0)
            valid_table(keys, {t: h})
            for s in rows:
                if sub(t, s) and sub(s, h):
                    loads[s] += p
    return {s: loads[s] for s in rows}


def local_capacities(w, keys):
    universe = words(len(keys[0]))
    return {t: max(sum(x for s, x in w.items() if sub(t, s) and sub(s, h))
                   for h in universe if sub(t, h)) for t in keys}


def verify_bound(data, bound):
    rows = expand(data)
    if not bound['include_empty']:
        rows = {r: w for r, w in rows.items() if set(r) != {'?'}}
    check(len(rows) == bound['rows'] and data['k'] == bound['k'])
    keys = allowed(rows, data['k'])
    least = min(load_vector(rows, keys, bound['table']).values())
    f = bound['dual_frequencies']
    check(f and f.keys() <= rows.keys() and all(type(x) is int and x > 0 for x in f.values()))
    caps = local_capacities(f, keys)
    check(caps == bound['dual_capacities'])
    check(least == Fraction(sum(caps.values()), sum(f.values())) == Fraction(bound['max_min_load']))
    check((least >= 1) == bound['fractional_feasible'])
    return str(least)


def replay(data, result, audit=None):
    freq = expand(data)
    n = len(next(iter(freq)))
    check(n == result['width'] and len(freq) == result['unique_rows'])
    k = data['k']
    perfect_k = result['minimum_perfect_k']
    check(k == result['k'] and 0 <= perfect_k <= n)
    receipt = {}
    for field, cost in [('perfect', perfect_k), ('optimum', k)]:
        out = result[field]
        keys = allowed(freq, cost)
        table = out['table']
        valid_table(keys, table)
        seen = {}
        success = table_bits = 0
        groups = defaultdict(Counter)
        for item in out['encoding']:
            s, w, t = item['row'], item['weight'], item['key']
            check(s not in seen and freq[s] == w and t in table and sub(t, s))
            seen[s] = w
            ok = sub(s, table[t])
            check(item['ok'] is ok)
            check(ok or not any(sub(a, s) and sub(s, h) for a, h in table.items()))
            success += w * ok
            for j, b in enumerate(s, 1):
                if b != '?':
                    groups[t, j][b] += w
                    table_bits += w * (table[t][j-1] != b)
        check(seen == freq)
        check(success == out['score'] and sum(freq.values()) == out['total'])
        check(Fraction(out['accuracy']) == Fraction(success, out['total']))
        if field == 'perfect':
            check(success == out['total'])
            continue
        check((success == out['total']) == (k >= perfect_k))
        caps = local_capacities(freq, keys)
        check(caps == result['local_capacities'] and sum(caps.values()) == result['local_capacity_sum'])
        check(len(keys) == result['keys'])
        if 'fractional' in data:
            loads = load_vector(freq, keys, data['fractional'])
            f = result['fractional']
            check(f['load_histogram'] == Counter(map(str, loads.values())))
            check(Fraction(f['minimum_load']) == min(loads.values()))
            check(f['feasible'] == (min(loads.values()) >= 1))
            check(set(f['deficient']) == {r for r in freq if loads[r] < 1})
        nbits = sum(sum(v.values()) for v in groups.values())
        errors = sum(min(v['0'], v['1']) for v in groups.values())
        conflicts = [{'key': t, 'coordinate': i, 'counts_01': [v['0'], v['1']]}
                     for (t, i), v in sorted(groups.items()) if v['0'] and v['1']]
        check(result['fixed_encoding'] == {
            'known_bit_weight': nbits, 'majority_bit_errors': errors,
            'witness_bit_errors': table_bits, 'binary_conflicts': conflicts})
        row_errors = out['total'] - success
        check(row_errors <= errors <= table_bits <= n * row_errors)
        receipt = {'hits': success, 'total': out['total'], 'minimum_claim': perfect_k,
                   'bits': nbits, 'majority_errors': errors, 'table_bit_errors': table_bits}
        if audit and nbits:
            check(nbits <= 200000, 'too many records to expand into M01')
            records = [{'msg': t, 'coordinate': str(i), 'value': b}
                       for (t, i), v in groups.items() for b in v for _ in range(v[b])]
            a = audit(records, ['msg', 'coordinate'], 'value')
            check(a['min_errors'] == errors and a['groups'] == len(groups))
            receipt['M01'] = {k: a[k] for k in ('rows','groups','min_errors','gln_bound_bits')}
    return receipt


def saturation(hs, fixed_empty=None):
    """Every full word must have a distinct key: generate all such injections.

    Fill unused keys arbitrarily. Counts include multiplicity when a single table
    admits different choices of which key witnesses each full word.
    """
    rows = sorted({s for h in hs for s in down(h)})
    keys = allowed(rows, 1)
    n = len(hs[0])
    empty = '?' * n
    options = {t: {h: sum(1 << i for i, s in enumerate(rows) if sub(t, s) and sub(s, h))
                   for h in words(n) if sub(t, h)} for t in keys}
    if fixed_empty is not None:
        # A complete word equal to the fixed empty-key output has already been served.
        keys.remove(empty)
        hs = [h for h in hs if h != fixed_empty]
        used = options[empty][fixed_empty]
    else:
        used = 0
    stats = Counter()
    assignments = 0

    def visit(i, free, hits):
        nonlocal assignments
        if i == len(hs):
            assignments += 1
            for extras in product(*(options[t].values() for t in free)):
                x = hits
                for y in extras:
                    x |= y
                stats[x.bit_count()] += 1
            return
        for j, t in enumerate(free):
            if hs[i] in options[t]:
                visit(i+1, free[:j]+free[j+1:], hits | options[t][hs[i]])

    visit(0, keys, used)
    return {'rows': len(rows), 'full_assignments': assignments, 'trials': sum(stats.values()),
            'best_if_all_full': max(stats, default=-1),
            'histogram': {str(k): v for k, v in sorted(stats.items())}}


def brute(freq, k, cap=100000):
    """Direct enumeration, mainly for small independent regression tests."""
    keys = allowed(freq, k)
    n = len(keys[0])
    trials = 1
    for t in keys:
        trials *= 2**t.count('?')
    check(trials <= cap, 'brute-force table limit')
    options = [[sum(1 << i for i, s in enumerate(freq) if sub(t, s) and sub(s, h))
                for h in words(n) if sub(t, h)] for t in keys]
    best = 0
    for vals in product(*options):
        mask = 0
        for v in vals:
            mask |= v
        value = sum(w for i, w in enumerate(freq.values()) if mask >> i & 1)
        best = max(best, value)
    return best


def symmetry_orbit(hs):
    """Independent orbit generation: walk generators, not all 384 maps."""
    todo = [tuple(sorted(hs))]
    out = set(todo)
    while todo:
        a = todo.pop()
        for i in range(7):
            if i < 4:
                b = tuple(sorted(h[:i] + ('0' if h[i] == '1' else '1') + h[i+1:] for h in a))
            else:
                j = i-4
                b = tuple(sorted(h[:j] + h[j+1] + h[j] + h[j+2:] for h in a))
            if b not in out:
                todo.append(b)
                out.add(b)
    return out


def verify_census(census, special):
    seen = set()
    totals = Counter()
    breakdown = {i: Counter() for i in range(1,17)}
    gaps, classes, profiles = [], {}, Counter()
    projection = defaultdict(Counter)
    layer = symmetry_orbit(tuple(h for h in words(4) if h.count('1') == 2))
    low_bad = set()
    for rec in census['representatives']:
        hs, kind = rec['concepts'], rec['status']
        check(hs and len(set(hs)) == len(hs) and set(hs) <= set(words(4)))
        orbit = symmetry_orbit(hs)
        check(len(orbit) == rec['size'] and not (seen & orbit))
        seen.update(orbit)
        for label, h in special.items():
            if tuple(sorted(h)) in orbit:
                classes[label] = kind
        totals[kind] += len(orbit)
        profiles[kind] += 1
        breakdown[len(hs)][kind] += len(orbit)
        # Cardinalities of the four 3-coordinate projections, as a multiset,
        # are invariant on the signed-permutation orbit.
        maximum = max(len({x[:i]+x[i+1:] for x in hs}) for i in range(4))
        projection[maximum][kind] += len(orbit)
        if maximum <= 6 and kind != 'exact':
            low_bad.update(orbit)
        if kind == 'too_many':
            check(len(hs) > 9)
            continue
        rows = set(expand({'concepts': hs}))
        keys = allowed(rows, 1)
        if kind == 'exact':
            valid_table(keys, rec['table'])
            check(all(any(sub(t, s) and sub(s, h) for t, h in rec['table'].items()) for s in rows))
        elif kind == 'dual':
            w = rec['weights']
            check(w and set(w) <= rows and all(type(v) is int and v > 0 for v in w.values()))
            check(sum(local_capacities(w, keys).values()) < sum(w.values()))
        elif kind == 'gap':
            check(min(load_vector(rows, keys, rec['fractional']).values()) >= 1)
            cert = saturation(hs)
            check(cert['best_if_all_full'] == len(rows)-1)
            gaps.append({'concepts': hs, 'orbit_size': len(orbit), 'samples': len(rows),
                         'best_if_all_full': cert['best_if_all_full'],
                         'injection_trials_with_fills': cert['trials']})
        else:
            raise ValueError(kind)
    check(len(seen) == 65535 and totals == census['counts'])
    check(all(sum(breakdown[m].values()) == comb(16, m) for m in breakdown))
    check(classes == {k: 'gap' for k in special})
    check(low_bad == layer and len(layer) == 8)
    return {'counts': dict(totals), 'orbits': dict(profiles),
            'max_projection': {str(i): dict(x) for i, x in sorted(projection.items())},
            'only_bad_below_seven': sorted(layer),
            'injection_trials_with_fills': sum(x['injection_trials_with_fills'] for x in gaps),
            'by_size': {str(i): dict(count) for i, count in breakdown.items()}, 'gaps': gaps}


def low_dimensional():
    # n=3: any missing full word can be changed into 111 by flipping coordinates.
    d3 = {'???': '000', '0??': '001', '??0': '010', '?1?': '011',
          '?0?': '100', '??1': '101', '1??': '110'}
    # n=2: combine two independent copies on two disjoint coordinate pairs for n=4.
    d2 = {'??':'00', '0?':'01', '1?':'10', '?0':'00', '?1':'11'}
    for n, table in [(2,d2),(3,d3)]:
        valid_table(allowed(words(n), 1), table)
        for s in map(''.join, product('01?', repeat=n)):
            if s == '111':
                continue
            check(any(sub(t, s) and sub(s, h) for t, h in table.items()))
    return {'all_n2': d2, 'n3_except_111': d3}


def verify_dossier(m01_path=None):
    audit = None
    if m01_path is not None:
        import importlib.util
        check(hashlib.sha256(m01_path.read_bytes()).hexdigest() == M01_SHA256, 'M01 hash mismatch')
        spec = importlib.util.spec_from_file_location('trusted_reference', m01_path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        audit = module.audit
    out = {'M01_sha256': M01_SHA256 if audit else None}
    inputs = {}
    for name in ('gap', 'margin', 'weighted'):
        data = inputs[name] = read(BASE / (name + '.json'))
        out[name] = replay(data, read(BASE / (name+'-result.json')), audit)
    for name in ('gap', 'margin'):
        data = inputs[name]
        check(data['k'] == 1 and out[name]['total'] - out[name]['hits'] == 1)
        check(out[name]['minimum_claim'] == 2)
        check(min(load_vector(expand(data), allowed(expand(data), 1), data['fractional']).values()) >= 1)
    s9 = saturation(inputs['gap']['concepts'])
    check(s9['best_if_all_full'] == 68 and s9['trials'] == 1936)
    out['gap']['saturation'] = s9
    layer = inputs['margin']
    check(set(layer['concepts']) == {h for h in words(4) if h.count('1') == 2})
    s6 = {v: saturation(layer['concepts'], v) for v in ('0000', '0001', '0011')}
    check(max(a['best_if_all_full'] for a in s6.values()) == 62)
    out['margin']['saturation_by_empty'] = s6
    out['margin']['max_min_load'] = verify_bound(layer, read(BASE/'margin-bound.json'))
    rows = expand(layer)
    keys = allowed(rows, 1)
    loads = load_vector(rows, keys, layer['fractional'])
    check(min(x for r, x in loads.items() if r != '????') == Fraction(19,18))
    test = {r:1 for r in rows if r.count('?') == 1 or
            (r.count('?') == 2 and len(set(r)-{'?'}) == 1)}
    caps = local_capacities(test, keys)
    check(len(test) == 36 and caps['????'] == 6 and sum(caps.values()) == 38)
    out['margin']['uniform_test'] = {'size': len(test), 'capacity': caps}
    w = expand(inputs['weighted'])
    check(out['weighted']['minimum_claim'] == 1 and brute(w, 0) == out['weighted']['hits'] < sum(w.values()))
    out['small_tables'] = low_dimensional()
    out['census'] = verify_census(read(BASE / 'census.json'),
                                  {k: inputs[k]['concepts'] for k in ('gap','margin')})
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--m01', type=Path)
    ap.add_argument('--input', type=Path)
    ap.add_argument('--result', type=Path)
    ap.add_argument('--bound', type=Path)
    ap.add_argument('-o','--output', type=Path)
    a = ap.parse_args()
    if a.input:
        if not (a.result or a.bound) or a.m01:
            ap.error('use --input with --result and/or --bound, without --m01')
        data, out = read(a.input), {}
        if a.result:
            out['witness_only'] = replay(data, read(a.result))
        if a.bound:
            out['proved_max_min_load'] = verify_bound(data, read(a.bound))
    else:
        if a.result or a.bound:
            ap.error('--input missing')
        out = verify_dossier(a.m01)
    s = json.dumps(out, indent=2, ensure_ascii=False) + '\n'
    if a.output:
        a.output.write_text(s, encoding='utf8', newline='\n')
    else:
        sys.stdout.write(s)


if __name__ == '__main__':
    main()
