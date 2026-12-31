"""Exact finite sample compression with labelled keys, no side bits. Python 3.10+."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys


class Limit(ValueError):
    """No optimum is reported when the declared work bound is reached."""


def extends(s: str, partial: str) -> bool:
    return all(b == '?' or a == b for a, b in zip(s, partial))


def keys_of(s: str, k: int):
    indices = [j for j, b in enumerate(s) if b != '?']
    for size in range(min(k, len(indices)) + 1):
        for chosen in combinations(indices, size):
            partial = ['?'] * len(s)
            for i in chosen:
                partial[i] = s[i]
            yield ''.join(partial)


def read_input(data):
    """Return unique strings, integer weights and budget. Concepts generate a set."""
    if not isinstance(data, dict) or ('rows' in data) == ('concepts' in data):
        raise ValueError('provide exactly one of rows, concepts')
    if data.keys() - {'rows', 'concepts', 'weights', 'k', 'fractional'}:
        raise ValueError('unknown field')
    concept = 'concepts' in data
    a = data['concepts' if concept else 'rows']
    if not isinstance(a, list) or not a or not isinstance(a[0], str) or not a[0]:
        raise ValueError('samples must be a nonempty array of positive-width strings')
    n = len(a[0])
    alphabet = set('01' if concept else '01?')
    if any(not isinstance(r, str) or len(r) != n or set(r) - alphabet for r in a):
        raise ValueError('need equal-width binary strings (and ? in rows only)')
    k = data.get('k')
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError('k must be an integer in [0,width]')
    if concept:
        if 'weights' in data:
            raise ValueError('weights apply to explicit rows only')
        if n >= 8:
            raise Limit('concept closure exceeds the 240-row limit; use explicit rows')
        freq = {r: 1 for h in set(a) for r in keys_of(h, n)}
    else:
        w = data.get('weights', [1] * len(a))
        if not isinstance(w, list) or len(w) != len(a) or any(type(v) is not int or v <= 0 for v in w):
            raise ValueError('weights must be positive integer frequencies, one per row')
        freq = Counter()
        for r, v in zip(a, w):
            freq[r] += v
    if len(freq) > 240:
        raise Limit('more than 240 distinct partial rows')
    rows = sorted(freq, key=lambda r: (r.count('?'), r))
    return rows, [freq[r] for r in rows], k


def bits(x: int):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def fractional_certificate(rows, keys, table):
    if not isinstance(table, dict) or set(table) != set(keys):
        raise ValueError('fractional table needs a distribution for each legal key')
    loads = [Fraction(0) for _ in rows]
    n = len(rows[0])
    for key in keys:
        dist = table[key]
        if not isinstance(dist, dict) or not dist:
            raise ValueError('each distribution is a nonempty object')
        total = Fraction(0)
        for value, q in dist.items():
            if not isinstance(value, str) or len(value) != n or set(value) - set('01'):
                raise ValueError('invalid reconstruction word')
            if not extends(value, key):
                raise ValueError('reconstruction contradicts retained labels')
            if type(q) not in (str, int):
                raise ValueError('use a rational string or an integer; not a float')
            try:
                weight = Fraction(q)
            except (ValueError, ZeroDivisionError) as exc:
                raise ValueError('invalid rational mass') from exc
            if weight < 0:
                raise ValueError('negative probability')
            total += weight
            for i, r in enumerate(rows):
                if extends(r, key) and extends(value, r):
                    loads[i] += weight
        if total != 1:
            raise ValueError('each distribution must sum to 1')
    return {'feasible': min(loads) >= 1, 'minimum_load': str(min(loads)),
            'load_histogram': dict(sorted(Counter(map(str, loads)).items())),
            'deficient': [r for r, x in zip(rows, loads) if x < 1]}


class Problem:
    """Group possible reconstructions by the set of rows they can serve."""
    def __init__(self, rows, weights, k, limit):
        self.rows, self.weights, self.k = rows, weights, k
        n = len(rows[0])
        m = len(rows)
        if any(sum(comb(n - r.count('?'), i) for i in range(min(k, n-r.count('?'))+1))
               > limit for r in rows):
            raise Limit('too many keys for a row')
        eligible = {}
        for i, r in enumerate(rows):
            for key in keys_of(r, k):
                eligible[key] = eligible.get(key, 0) | (1 << i)
                if len(eligible) > limit:
                    raise Limit('too many distinct keys')
        self.keys = sorted(eligible, key=lambda t: (-t.count('?'), t))
        self.limit = limit
        self.full = (1 << m) - 1
        self.complete = sum(1 << i for i, r in enumerate(rows) if '?' not in r)
        self.by_row = [[] for _ in rows]
        self.by_key = []
        calls = 0
        columns = [(sum(1 << i for i, r in enumerate(rows) if r[j] == '0'),
                    sum(1 << i for i, r in enumerate(rows) if r[j] == '1'))
                   for j in range(n)]

        @lru_cache(None)
        def choices(mask):
            """Split on a disagreement. Keys are already respected by all rows in mask."""
            nonlocal calls
            calls += 1
            if calls > limit:
                raise Limit('too many residual conflict sets')
            for zero, one in columns:
                if mask & zero and mask & one:
                    return choices(mask & ~zero) | choices(mask & ~one)
            # No conflict. Fill all unconstrained coordinates with 0. A word may
            # serve extra rows; actual service is recomputed for each key below.
            return frozenset([''.join('1' if mask & one else '0' for _, one in columns)])

        total = 0
        for j, key in enumerate(self.keys):
            mask = eligible[key]
            groups = {}
            for value in sorted(choices(mask)):
                hits = sum(1 << i for i in bits(mask) if extends(value, rows[i]))
                groups.setdefault(hits, value)
            self.by_key.append(groups)
            total += len(groups)
            if total > limit:
                raise Limit('too many key-output options')
            for hits in groups:
                for i in bits(hits):
                    self.by_row[i].append((j, hits))
        self.option_count = total
        self.states = 0
        self.total = sum(weights)
        self.all_keys = (1 << len(self.keys)) - 1
        self.mass = (int.bit_count if all(w == 1 for w in weights)
                     else lru_cache(65536)(lambda mask: sum(weights[i] for i in bits(mask))))
        self.local = [max(map(self.mass, g)) for g in self.by_key]
        # Distinct rows on the same observed coordinates conflict. A key can
        # reconstruct at most one in each such group, even on a continuation.
        cliques = {}
        for i, r in enumerate(rows):
            support = tuple(j for j,b in enumerate(r) if b != '?')
            a, b = cliques.get(support, (0,0))
            for j, _ in self.by_row[i]:
                b |= 1 << j
            cliques[support] = (a | (1 << i), b)
        self.cliques = list(cliques.values())

    def unavoidable(self, active, unused, cutoff):
        loss = 0
        for group, legal in self.cliques:
            residual = group & active
            excess = residual.bit_count() - (legal & unused).bit_count()
            if excess > 0:
                if loss + excess > cutoff:
                    return loss + excess
                loss += sum(sorted(self.weights[i] for i in bits(residual))[:excess])
                if loss > cutoff:
                    break
        return loss

    def search(self, perfect_only=False):
        """Try loss budgets, branching on one row: assign an output, or miss it."""
        w, mass = self.weights, self.mass
        # Split the coordinates into consecutive pairs. For a complete pair
        # 00,01,10,11 use ??,0?,1?,?1 respectively. For a singleton send
        # itself. Concatenating is unambiguous as the key retains positions.
        n = len(self.rows[0])
        if self.k >= (n + 1) // 2:
            desired = {}
            index = {key: j for j, key in enumerate(self.keys)}
            paircode = {'00': '??', '01': '0?', '10': '1?', '11': '?1'}
            for i, r in enumerate(self.rows):
                parts = [r[j:j+2] for j in range(0, n, 2)]
                key = ''.join(paircode.get(part, part) for part in parts)
                j = index[key]
                desired[j] = desired.get(j, 0) | (1 << i)
            return tuple((j, next(x for x in self.by_key[j] if x & a == a))
                         for j, a in desired.items())
        order = sorted(range(len(w)), key=lambda i: (
            not (self.complete >> i & 1), len(self.by_row[i]), -w[i], i))

        @lru_cache(65536)
        def feasible(active, unused, budget):
            self.states += 1
            if self.states > self.limit:
                raise Limit(f'k={self.k}: decision states exceed {self.limit}')
            if mass(active) <= budget:
                return ()
            if not unused:
                return None
            if self.unavoidable(active, unused, budget) > budget:
                return None
            i = next(i for i in order if active >> i & 1)
            cand = [(j, hits) for j, hits in self.by_row[i] if unused >> j & 1]
            cand.sort(key=lambda p: (-mass(active & p[1]), p[0], p[1]))
            for j, hits in cand:
                path = feasible(active & ~hits, unused ^ (1 << j), budget)
                if path is not None:
                    return ((j, hits),) + path
            if w[i] <= budget:
                return feasible(active ^ (1 << i), unused, budget - w[i])
            return None

        try:
            best = feasible(self.full, self.all_keys, 0)
            if best is not None or perfect_only:
                return best
            # Start with a constructive lower bound: spend the empty message on a
            # maximum-weight compatible set. Binary search is exact for frequencies.
            lo = max(1, self.total - sum(self.local),
                     self.unavoidable(self.full, self.all_keys, self.total))
            hi = self.total - self.local[0]
            best = ((0, max(self.by_key[0], key=mass)),)
            if lo < hi:
                path = feasible(self.full, self.all_keys, lo)
                if path is not None:
                    return path
                lo += 1
            while lo < hi:
                mid = (lo + hi) // 2
                path = feasible(self.full, self.all_keys, mid)
                if path is None:
                    lo = mid + 1
                else:
                    best, hi = path, mid
            return best
        finally:
            feasible.cache_clear()

    def render(self, plan):
        table = {self.keys[j]: self.by_key[j][hits] for j, hits in plan}
        # For each row record a legal retained key; choose the empty key on a miss.
        enc = []
        empty = self.keys[0]
        table.setdefault(empty, empty.replace('?', '0'))
        success = 0
        for r, w in zip(self.rows, self.weights):
            key = next((t for t, h in table.items() if extends(r, t) and extends(h, r)), empty)
            hit = extends(table[key], r)
            enc.append({'row': r, 'weight': w, 'key': key, 'ok': hit})
            if hit:
                success += w
        return {'score': success, 'total': self.total, 'accuracy': str(Fraction(success, self.total)),
                'table': table, 'encoding': enc}


def bit_diagnostics(witness):
    """Minimum bit mistakes by (chosen key, known coordinate), not whole-row loss."""
    groups = {}
    table_errors = 0
    for e in witness['encoding']:
        k, w = e['key'], e['weight']
        for i, b in enumerate(e['row']):
            if b != '?':
                counts = groups.setdefault((k, i), [0, 0])
                counts[int(b)] += w
                table_errors += w * (witness['table'][k][i] != b)
    return {'known_bit_weight': sum(sum(c) for c in groups.values()),
            'majority_bit_errors': sum(min(c) for c in groups.values()),
            'witness_bit_errors': table_errors,
            'binary_conflicts': [{'key': k, 'coordinate': i+1, 'counts_01': c}
                                 for (k, i), c in sorted(groups.items()) if min(c)]}


def solve(data, limit=250000):
    if type(limit) is not int or limit < 1:
        raise ValueError('limit must be a positive integer')
    rows, w, k = read_input(data)
    p = Problem(rows, w, k, limit)
    path = p.search()
    witness = p.render(path)
    out = {'width': len(rows[0]), 'unique_rows': len(rows), 'k': k,
           'optimum': witness, 'fixed_encoding': bit_diagnostics(witness),
           'local_capacities': dict(zip(p.keys, p.local)),
           'local_capacity_sum': sum(p.local),
           'keys': len(p.keys), 'options': p.option_count, 'states': p.states}
    if 'fractional' in data:
        out['fractional'] = fractional_certificate(rows, p.keys, data['fractional'])
    # Monotone decision problem. Maximal observed length trivially suffices:
    # send each row itself, instead of enumerating all its subsets.
    n = len(rows[0])
    high = max(n - r.count('?') for r in rows)
    low = 0
    if witness['score'] < sum(w):
        low = k + 1
    else:
        high = min(k, high)
    perfect = None
    while low < high:
        m = (low + high) // 2
        trial = Problem(rows, w, m, limit)
        proof = trial.search(perfect_only=True)
        if proof is not None:
            high = m
            perfect = trial.render(proof)
        else:
            low = m + 1
    if low == k:
        perfect = witness
    if perfect is None:
        if low == max(n - r.count('?') for r in rows):
            perfect = {'score': sum(w), 'total': sum(w), 'accuracy': '1',
                       'table': {r: r.replace('?', '0') for r in rows},
                       'encoding': [{'row': r, 'weight': v, 'key': r, 'ok': True}
                                    for r, v in zip(rows, w)]}
        else:
            trial = Problem(rows, w, low, limit)
            perfect = trial.render(trial.search(perfect_only=True))
    if perfect['score'] != sum(w):
        raise AssertionError('perfect witness missing')
    out.update(minimum_perfect_k=low, perfect=perfect)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('-o', '--output', type=Path)
    parser.add_argument('--limit', type=int, default=250000)
    args = parser.parse_args()
    try:
        report = solve(json.loads(args.input.read_text(encoding='utf-8-sig')), args.limit)
    except (ValueError, OSError, RecursionError) as e:
        parser.error(str(e))
    text = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        args.output.write_text(text, encoding='utf-8', newline='\n')
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
