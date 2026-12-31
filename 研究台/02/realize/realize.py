"""Switched boundary observations, exact finite completions, and discrepancy budgets.

The data are *all* nonempty words costing at most limit. Row-vector convention:
AB means M_A M_B. A model is an arbitrary family of rational matrices; no
positivity, row-stochasticity, symmetry or stability constraint is imposed.

This is an independent extension of the single-mode M245 problem.
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from fractions import Fraction as F
import json
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("use integer entries or exact rational strings")
    try:
        return F(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational entry") from exc


def show(a):
    return [[str(x) for x in row] for row in a]


def zeros(m, n):
    return [[F(0)] * n for _ in range(m)]


def unit(n, i):
    return [F(j == i) for j in range(n)]


def identity(n):
    return [unit(n, i) for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    cols = transpose(b)
    return [[sum((s * t for s, t in zip(x, y) if s and t), F(0))
             for y in cols] for x in a]


def plus(a, b, scale=1):
    return [[s + scale * t for s, t in zip(x, y)] for x, y in zip(a, b)]


def visible(a, b):
    return [row[:b] for row in a[:b]]


def serialize(model):
    return {a: show(m) for a, m in model.items()}


def word_cost(w, costs):
    return sum(costs[x] for x in w)


def _unique_object(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, "duplicate JSON key: " + k)
        out[k] = v
    return out


def parse(doc):
    required = {'cap', 'returns'}
    allowed = required | {'predict', 'limit', 'costs', 'visible', 'parameters'}
    require(type(doc) is dict and required <= doc.keys() <= allowed,
            "expected cap and returns, with optional costs, limit, visible, predict, parameters")
    h, raw = doc['cap'], doc['returns']
    require(type(h) is int and h >= 0, "cap must be a nonnegative integer")
    require(type(raw) is dict and all(type(w) is str and w for w in raw),
            "returns must be an object with nonempty word keys")
    costs = doc.get('costs', {a: 1 for w in raw for a in w})
    require(type(costs) is dict and costs and all(
        type(a) is str and len(a) == 1 and type(c) is int and c >= 1
        for a, c in costs.items()), "one character per mode, positive integer costs")
    costs = dict(sorted(costs.items()))
    predict = doc.get('predict', [])
    require(type(predict) is list and all(type(w) is str and set(w) <= costs.keys()
            for w in predict) and all(set(w) <= costs.keys() for w in raw),
            "unknown mode in returns or predictions")
    spent = {w: word_cost(w, costs) for w in raw}
    limit = doc.get('limit', max(spent.values(), default=0))
    require(type(limit) is int and limit >= max(spent.values(), default=0),
            "invalid limit or over-budget data")
    for w in ['', *raw]:
        for a, c in costs.items():
            if spent.get(w, 0) + c <= limit:
                require(w + a in raw, "missing word: " + w + a)
    sample = next(iter(raw.values()), None)
    b = doc.get('visible', len(sample) if type(sample) is list else None)
    require(type(b) is int and b > 0, "positive visible dimension required, explicit if no observations")
    z = {}
    for w in sorted(raw, key=lambda x: (spent[x], len(x), x)):
        mat = raw[w]
        require(type(mat) is list and len(mat) == b and
                all(type(row) is list and len(row) == b for row in mat),
                "inconsistent boundary matrix size")
        z[w] = [[rational(x) for x in row] for row in mat]
    params = doc.get('parameters')
    require(params is None or type(params) is list, "parameters must be a list")
    return b, h, costs, spent, limit, z, predict, None if params is None else list(map(rational, params))


def first_returns(z):
    u = {}
    for word, value in z.items():      # increasing price, hence all prefixes earlier
        u[word] = value
        for j in range(1, len(word)):
            u[word] = plus(u[word], multiply(u[word[:j]], z[word[j:]]), -1)
    return u


class RowSpace:
    """Incremental elimination in encounter order; keep coefficients in original rows."""
    def __init__(self):
        self.pivots = []                # (pivot column, normalized row, coefficient list)
        self.source_count = 0
        self.null = []

    def reduce(self, row):
        x = list(row)
        coeff = [F(0)] * self.source_count
        for i, y, c in self.pivots:
            if x[i]:
                a = x[i]
                x = [u - a * v for u, v in zip(x, y)]
                for j, v in enumerate(c):
                    coeff[j] += a * v
        return x, coeff

    def insert(self, row, keep=True):
        rem, coeff = self.reduce(row)
        k = next((i for i, x in enumerate(rem) if x), None)
        if k is None and not keep:
            return False, coeff
        self.source_count += 1
        z = [-v for v in coeff] + [F(1)]
        if k is None:
            self.null.append(z)
        else:
            t = rem[k]
            self.pivots.append((k, [v/t for v in rem], [v/t for v in z]))
        return k is not None, coeff


def flag(u, b, costs, spent, limit, reverse=False):
    """Choose a price-ordered prefix tree. For the other flag read transposed reversed words."""
    def orient(w):
        return w[::-1] if reverse else w

    def row(v, futures):
        word, i = v
        if reverse:
            return [u[(word+s)[::-1]][j][i] for s in futures for j in range(b)]
        return [x for s in futures for x in u[word+s][i]]

    cheapest = min(costs.values())
    levels = sorted({w for w in spent.values() if w + cheapest <= limit})
    prefixes, increments, basis, records = [], [], [], {}
    # A child may have bottom states as its parent. The root's b rows are
    # visible and not included in the hidden basis.
    candidates = {}
    for a, c in costs.items():
        if c + cheapest <= limit:
            candidates.setdefault(c, []).extend((a, i) for i in range(b))
    for c in levels:
        selected_before = len(basis)
        queue = sorted(candidates.pop(c, []))
        if not queue:
            continue
        available = [orient(w) for w in u if spent[w] <= limit-c]
        E = RowSpace()
        for v in basis:
            E.insert(row(v, available))
        earlier_rank = len(E.pivots)
        for v in queue:
            fresh, coeff = E.insert(row(v, available), keep=False)
            if fresh:
                records[v] = ('tree', len(basis))
                basis.append(v)
                for a, price in costs.items():
                    if c + price + cheapest <= limit:
                        candidates.setdefault(c+price, []).append((v[0]+a, v[1]))
            else:
                records[v] = ('mix', coeff, E.null)
        g = len(basis)-selected_before
        increments.append(dict(cost=c, row_rank=len(E.pivots), old_rank=earlier_rank,
                               gain=g, total=len(basis), candidates=len(queue)))
    for w, i in basis:
        prefixes.append(dict(word=orient(w), index=i, cost=spent[orient(w)]))
    return prefixes, increments, records


def complete(u, b, costs, limit, left, records, parameters):
    """Independent affine slots after fixing every selected prefix to its coordinate vector."""
    r = len(left)
    model = {a: zeros(b+r, b+r) for a in costs}
    slots = []

    def free(a, i, j, value=0):
        model[a][i][j] = F(value)
        slots.append(dict(mode=a, row=i, start=j, direction=['1']))

    def outgoing(a, i, label):
        rec = records.get(label)
        if rec is None:
            # No one-letter continuation fits the remaining budget.
            for j in range(r):
                free(a, i, b+j)
        elif rec[0] == 'tree':
            model[a][i][b+rec[1]] = F(1)
        else:
            _, coords, null = rec
            model[a][i][b:b+len(coords)] = coords
            for v in null:
                slots.append(dict(mode=a, row=i, start=b, direction=list(map(str, v))))

    for a, c in costs.items():
        for i in range(b):
            if c <= limit:
                model[a][i][:b] = u[a][i]
            else:
                for j in range(b):
                    free(a, i, j)
            outgoing(a, i, (a, i))
        for j, v in enumerate(left):
            w, i = v['word'], v['index']
            if v['cost'] + c <= limit:
                model[a][b+j][:b] = u[w+a][i]
            else:
                for k in range(b):
                    free(a, b+j, k)
            outgoing(a, b+j, (w+a, i))
    if parameters is not None:
        require(len(parameters) == len(slots), "wrong number of affine parameters")
        for s, alpha in zip(slots, parameters):
            row = model[s['mode']][s['row']]
            for t, x in enumerate(s['direction']):
                row[s['start']+t] += alpha * F(x)
    return model, slots


def forecast(model, b, word):
    n = len(next(iter(model.values())))
    state = identity(n)[:b]
    unread = [x[:] for x in state]  # no positive-time return recorded yet
    when = zeros(b, n)
    first = zeros(b, b)
    for k, a in enumerate(word, 1):
        state = multiply(state, model[a])
        unread = multiply(unread, model[a])
        when = multiply(when, model[a])
        first = visible(unread, b)
        for i in range(b):
            for j in range(b):
                when[i][j] += k * first[i][j]
                unread[i][j] = F(0)
    return dict(word=word, all_returns=show(visible(state, b)), first_returns=show(first),
                first_time_mass=show(visible(when, b)))


def check_observations(model, b, z):
    states = {'': identity(len(next(iter(model.values()))))[:b]}
    for w, value in z.items():
        states[w] = multiply(states[w[:-1]], model[w[-1]])
        if visible(states[w], b) != value:
            raise ArithmeticError("construction mismatch at " + w)


def dual_vector(model, b, right, j):
    # R consists of the selected suffix columns. Solve u R = e_j.
    R = RowSpace()
    for v in right:
        word = v['word']
        col = [[row[v['index']]] for row in model[word[-1]][b:]]
        for a in reversed(word[:-1]):
            col = multiply([x[b:] for x in model[a][b:]], col)
        R.insert([x[0] for x in col])
    # Reduce the identity against R^T: coefficients in the j-th
    # coordinate of e_i = sum_j coeff[i,j] R_j give u_i.
    if len(R.pivots) != len(right):
        raise ArithmeticError("right columns failed independence")
    return [R.reduce(unit(len(right), i))[1][j] for i in range(len(right))]


def layers(flag):
    result = {0: None}
    for i, row in enumerate(flag):
        result.setdefault(row['cost'], i)
    return result


def next_witness_cost(left, right, costs, spent, limit, slack):
    # Minimize the unseen price, then the required extra dimension.
    # No least price can use a middle word whose proper prefix alone
    # already costs more than limit.
    Q, P = layers(left), sorted(layers(right))
    candidates = {}
    for v, charge in [('', 0), *spent.items()]:
        if len(v) > slack:
            continue
        for a, c in costs.items():
            w = v+a
            x = charge+c
            if x not in candidates or (len(w),w) < (len(candidates[x]),candidates[x]):
                candidates[x] = w
    best = None
    for q in Q:
        for z, w in candidates.items():
            k = bisect_right(P, limit-q-z)
            if k < len(P):
                row = (q+z+P[k], len(w), q, w, P[k])
                if best is None or row < best:
                    best = row
    return None if best is None else best[2:]


def witness(model, b, left, right, costs, q, middle, p, delta):
    """Insert a labelled chain. Trigger price q; release price p. Zero means a visible endpoint."""
    n = len(next(iter(model.values())))
    r = n-b
    d = len(middle)-1
    start, end = layers(left)[q], layers(right)[p]
    if q:
        v = [F(0)]*b + unit(r, start)
        x, i = left[start]['word'], left[start]['index']
    else:
        v = unit(n,0)
        x, i = '', 0
    if p:
        u = [F(0)]*b + dual_vector(model,b,right,end)
        y, j = right[end]['word'], right[end]['index']
    else:
        u = unit(n,0)
        y, j = '', 0
    alt = {a: [row+[F(0)]*d for row in m] + zeros(d,n+d) for a,m in model.items()}
    if d == 0:
        m = alt[middle]
        for k in range(n):
            for l in range(n):
                m[k][l] += delta * v[k] * u[l]
    else:
        for k in range(n):
            alt[middle[0]][k][n] = delta * v[k]
            alt[middle[-1]][n+d-1][k] = u[k]
        for k, a in enumerate(middle[1:-1]):
            alt[a][n+k][n+k+1] = F(1)
    word = x + middle + y
    base_value = forecast(model,b,word)['all_returns']
    alt_value = forecast(alt,b,word)['all_returns']
    if F(alt_value[i][j])-F(base_value[i][j]) != delta:
        raise ArithmeticError("discrepancy was not realized")
    return dict(first_difference=word_cost(word,costs), word=word, entry=[i,j], delta=str(delta),
                components=dict(left=q,middle=middle,right=p), alternative_hidden=r+d,
                predicted=base_value, alternative_value=alt_value, alternative=serialize(alt))


def extreme_pair(model,b,left,right,costs,d,delay=None):
    """Two compatible systems meeting the worst-case stopping budget.

    If 0 < delay < d, only that many steps of the secondary loop are used.
    """
    a = max(costs, key=costs.get)
    q,p = max(layers(left)),max(layers(right))
    entry = witness(model,b,left,right,costs,q,a*(1+d),p,F(1))
    if delay is None:
        delay = d
    require(type(delay) is int and 0 <= delay <= d, 'bad secondary delay')
    if delay == 0:
        return dict(base=serialize(model),challenger=entry['alternative'],
                    first_difference=entry['first_difference'],word=entry['word'],
                    entry=entry['entry'],predicted=entry['predicted'],
                    alternative_value=entry['alternative_value'])
    X = {a:[[F(x) for x in row] for row in m] for a,m in entry['alternative'].items()}
    n = len(X[a])-d
    i,j = entry['entry']
    word = entry['word']
    k = layers(left)[q]
    cut = len(left[k]['word']) if q else 0
    longer = word[:cut]+a*delay+word[cut:]
    base_value = forecast(X,b,longer)['all_returns']
    X[a][n+delay-1][n] += F(1)
    alt_value = forecast(X,b,longer)['all_returns']
    if F(alt_value[i][j])-F(base_value[i][j]) != 1:
        raise ArithmeticError('twin-chain certificate failed')
    return dict(base=entry['alternative'],challenger=serialize(X),
                first_difference=word_cost(longer,costs),word=longer,entry=[i,j],
                predicted=base_value,alternative_value=alt_value)


def solve(doc, *, insert=None, pair=False, delay=None):
    b,h,costs,spent,N,z,predict,parameters = parse(doc)
    u = first_returns(z)
    L,LG,records = flag(u,b,costs,spent,N)
    R,RG,_ = flag(u,b,costs,spent,N,reverse=True)
    r = len(L)
    if len(R) != r:
        raise ArithmeticError("dual rank mismatch")
    P,Q = layers(R),layers(L)
    p,q = max(P),max(Q)
    largest = max(costs.values())
    info = dict(limit=N,visible=b,cap=h,costs=costs,hidden_rank=r,reach=p,observe=q,
                universal_prefix=(2*h+1)*largest,
                certificate=dict(left=L,right=R,left_levels=LG,right_levels=RG))
    if r > h:
        return dict(status='inconsistent',**info)
    model,slots = complete(u,b,costs,N,L,records,parameters)
    check_observations(model,b,z)
    d = h-r
    threshold = q+p+(1+d)*largest
    stable = N >= threshold
    info.update(status='unique' if stable else 'undetermined',
                min_prefix=threshold if stable else None, minimum_model_threshold=threshold,
                worst_case_prefix=threshold if stable else threshold + d*largest,
                first_price_spectrum=dict(left=sorted(Q),right=sorted(P),middle_lengths=[1,1+d],
                                          above=N), free_parameters=len(slots), directions=slots,
                realization=serialize(model))
    # Give a sharp witness for one less unit (stable), otherwise an
    # actual disagreement at the first affordable new informative level.
    early = None if stable else next_witness_cost(L,R,costs,spent,N,d)
    if not stable:
        if not early:
            raise ArithmeticError("missing sharp opponent")
        info['next_difference'] = early[0]+word_cost(early[1],costs)+early[2]
        info['next_opponent_hidden'] = r+len(early[1])-1
    if insert is None:
        delta = F(1)
        if stable:
            a = next(a for a,c in costs.items() if c==largest)
            chosen = q,a*(1+d),p
        else:
            chosen = early
    else:
        require(type(insert) in (list,tuple) and len(insert)==4,'expected left, middle, right, delta')
        a,w,c,zval = insert
        require(type(a) is int and type(c) is int and a in Q and c in P and
                type(w) is str and 1<=len(w)<=1+d and set(w)<=costs.keys(),'invalid connector')
        delta = rational(zval)
        require(delta and a+word_cost(w,costs)+c > N,'the connector must give a new cost and nonzero change')
        chosen = a,w,c
    info['witness'] = witness(model,b,L,R,costs,*chosen,delta)
    if pair or delay is not None:
        require(not stable,'compatible pair requires an ambiguous prefix')
        info['pair_witness'] = extreme_pair(model,b,L,R,costs,d,delay)
    info['predictions'] = [forecast(model,b,w) for w in predict]
    info['guaranteed_by_prefix'] = [stable or word_cost(w,costs)<info['next_difference'] for w in predict]
    return info


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('--insert',nargs=4,metavar=('LEFT','MIDDLE','RIGHT','DELTA'))
    cli.add_argument('--pair',action='store_true',help='expand a worst-cost pair for an ambiguous prefix')
    cli.add_argument('--delay',type=int,help='secondary loop length between zero and the unused dimension')
    opt = cli.parse_args()
    try:
        spec=json.loads(opt.input.read_text('utf-8-sig'),object_pairs_hook=_unique_object)
        connector=opt.insert
        if connector:connector=(int(connector[0]),connector[1],int(connector[2]),connector[3])
        print(json.dumps(solve(spec,insert=connector,pair=opt.pair,delay=opt.delay),
                         indent=2,ensure_ascii=False))
    except (OSError,ValueError,ZeroDivisionError) as exc:
        cli.error(str(exc))
