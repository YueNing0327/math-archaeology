"""Independent exhaustive and regression tests. No network, no dependencies."""
from copy import deepcopy
from itertools import product
import random
import unittest

import decoder as d
from lookup import lookup, index
import margin as lp
import verify as v


class DecoderTests(unittest.TestCase):
    def test_all_two_positions(self):
        # All nonempty frequencies 0,1,2 on the 9 possible partial samples.
        # Enumerate every consistent decoder on the full message alphabet.
        rows = list(map(''.join, product('01?', repeat=2)))
        options = []
        for k in (0,1):
            keys = v.allowed(rows, k)
            possible = [[sum(1 << i for i, s in enumerate(rows) if v.sub(t,s) and v.sub(s,h))
                         for h in v.words(2) if v.sub(t,h)] for t in keys]
            masks = set()
            for vals in product(*possible):
                mask = 0
                for x in vals:
                    mask |= x
                masks.add(mask)
            options.append([[i for i in range(9) if mask >> i & 1] for mask in masks])
        count = 0
        for w in product(range(3), repeat=9):
            if not any(w):
                continue
            data = {'rows': [s for s,q in zip(rows,w) if q],
                    'weights': [q for q in w if q]}
            best = [max(sum(w[j] for j in hit) for hit in menus) for menus in options]
            self.assertEqual(best[1], sum(w))
            for k in (0,1):
                out = d.solve({**data, 'k': k})
                self.assertEqual(out['optimum']['score'], best[k])
                self.assertEqual(out['minimum_perfect_k'], int(best[0] != sum(w)))
            count += 1
        self.assertEqual(count, 19682)

    def test_small_primal_dual(self):
        rows = list(map(''.join, product('01?', repeat=2)))
        for j in range(1, 512):
            for k in (0,1):
                sample = {'rows': [s for i,s in enumerate(rows) if j >> i & 1], 'k': k}
                out = lp.analyse(sample, include_empty=True)
                v.verify_bound(sample, out)
                self.assertEqual(out['fractional_feasible'], d.solve(sample)['minimum_perfect_k'] <= k)

    def test_random_three_positions(self):
        rnd = random.Random(6221)
        rows = list(map(''.join, product('01?', repeat=3)))
        for i in range(32):
            support = rnd.sample(rows, rnd.randrange(2, 9)) if i < 24 else rows
            data = {'rows':support, 'weights':[rnd.randint(1,30) for _ in support], 'k':1}
            out = d.solve(data)
            freq = v.expand(data)
            self.assertEqual(out['optimum']['score'], v.brute(freq, 1))
            v.replay(data, out)
            oracle = 2 if set(v.words(3)) <= freq.keys() else int(v.brute(freq, 0) < sum(freq.values()))
            self.assertEqual(out['minimum_perfect_k'], oracle)

    def test_large_weight_and_duplicate_rows(self):
        q = 10**50
        data = {'rows':['??','01','11','01'], 'weights':[3, q, q+3, 5], 'k':0}
        out = d.solve(data)
        self.assertEqual(out['optimum']['score'], q+8)
        self.assertEqual(out['optimum']['total'], 2*q+11)
        self.assertEqual(out['unique_rows'], 3)
        v.replay(data, out)

    def test_block_decoding_and_empty_sample(self):
        for n,k in [(1,1),(2,2),(3,2),(4,2)]:
            data = {'concepts':v.words(n), 'k':k}
            out = d.solve(data)
            self.assertEqual(out['minimum_perfect_k'], (n+1)//2)
            v.replay(data, out)
        for n in [1,2,3,4,7]:
            data = {'rows':['?'*n], 'k':n}
            out = d.solve(data)
            self.assertEqual(out['minimum_perfect_k'], 0)
            self.assertEqual(out['optimum']['score'],1)
            self.assertEqual(out['fixed_encoding']['known_bit_weight'],0)

    def test_full_cube_clique_bound(self):
        data = {'concepts':v.words(4), 'k':1}
        out = d.solve(data)
        # At least 16-9 failures on complete words and 8-7 on each triple.
        self.assertEqual(out['optimum']['score'], 81-(16-9)-4*(8-7))
        v.replay(data,out)

    def test_lookup_transports(self):
        records = index()
        rng = random.Random(40903)
        for rep, entry in records.items():
            perm = rng.sample(range(4),4)
            flip = rng.choices([0,1], k=4)
            hs = [''.join(str(int(s[j])^a) for j,a in zip(perm,flip)) for s in rep]
            out = lookup(hs, records)
            self.assertEqual(out['status'],entry['status'])
            self.assertEqual(out['representative'],list(rep))
            rows = v.expand({'concepts':hs})
            keys = v.allowed(rows,1)
            if 'table' in out:
                v.valid_table(keys,out['table'])
                self.assertTrue(all(any(v.sub(t,s) and v.sub(s,h)
                                        for t,h in out['table'].items()) for s in rows))
            elif 'weights' in out:
                w = out['weights']
                self.assertTrue(w.keys() <= rows.keys())
                self.assertLess(sum(v.local_capacities(w,keys).values()), sum(w.values()))
            else:
                self.assertGreaterEqual(min(v.load_vector(rows,keys,out['fractional']).values()),1)

    def test_reproducible_reports(self):
        for name in ('gap','margin','weighted'):
            data = v.read(v.BASE/(name+'.json'))
            out = d.solve(data)
            self.assertEqual(out, v.read(v.BASE/(name+'-result.json')))
            v.replay(data,out)
        data = v.read(v.BASE/'margin.json')
        bound = lp.analyse(data)
        self.assertEqual(bound, v.read(v.BASE/'margin-bound.json'))
        self.assertEqual(v.verify_bound(data,bound),'19/18')

    def test_rejects_bad_requests(self):
        for data in [None, {}, {'concepts':['?'], 'k':0}, {'rows':["",""],'k':1},
                     {'rows':["3a"],'k':1}, {'rows':['1','??'],'k':1},
                     {'rows':['0'], 'k':True}, {'rows':['1'], 'k':-1},
                     {'rows':['01'], 'k':3}, {'rows':['0'], 'weights':[0], 'k':0},
                     {'rows':['1'], 'weights':[True], 'k':0},
                     {'rows':['0'], 'k':0,'fractional':{'?':{'0':0.5}}},
                     {'rows':['0'], 'k':0,'fractional':{'?':{'0':'1/0'}}},
                     {'rows':['0'], 'k':0,'fractional':{'?':{'0':2,'1':-1}}},
                     {'rows':['0'], 'k':1,'fractional':{'?':{'0':1},'0':{'1':1}}}]:
            with self.assertRaises(ValueError):
                d.solve(data)
        with self.assertRaises(d.Limit):
            d.solve({'rows':['111','000'], 'k':1}, limit=1)
        with self.assertRaises(d.Limit):
            lp.analyse({'rows':['1'], 'k':0}, pivot_limit=0)

    def test_rejects_tampering(self):
        data = v.read(v.BASE/'margin.json')
        out = v.read(v.BASE/'margin-result.json')
        out['optimum']['encoding'][0]['ok'] = False
        with self.assertRaises(ValueError):
            v.replay(data,out)
        bound = v.read(v.BASE/'margin-bound.json')
        for field in ['dual_frequencies','dual_capacities']:
            forged = deepcopy(bound)
            key = next(iter(forged[field]))
            forged[field][key] += 1
            with self.assertRaises(ValueError):
                v.verify_bound(data,forged)


if __name__ == '__main__':
    unittest.main()
