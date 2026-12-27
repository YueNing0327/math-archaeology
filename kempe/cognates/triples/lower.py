"""Check a particular weighted design by integer Gram pivots; no NumPy."""
from pathlib import Path
from math import isqrt
from itertools import combinations
import csv

LIMITS = tuple((d*d, s*s) for d in (1, 3, 5) for s in (9, 11, 13))
PAIRS = tuple(combinations(range(9), 2))
QC = [(53-lo)*(hi-53) for lo, hi in LIMITS]
W = [0] + [4*QC[i]*QC[j] for i, j in PAIRS]
K = 10**24
D = 10**15
WIN = (45, 197, 212)


def row(mask, numerator):
    q = [(numerator-l*D)*(h*D-numerator) for l, h in LIMITS]
    delta = [isqrt(l*h) for l, h in LIMITS]
    out = [4*numerator*D*K]
    for i, j in PAIRS:
        neg = ((mask >> i) ^ (mask >> j)) & 1
        sign = 1-2*neg
        exact = q[i]+q[j]+((delta[i]-delta[j])*D)**2
        out.append(K*exact-2*sign*isqrt(K*K*q[i]*q[j]))
    return out


def positive(a):
    """Bareiss identity: pivot j equals leading principal minor of order j+1."""
    last = 1
    for i in range(len(a)):
        pivot = a[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1,len(a)):
            for k in range(i+1, j+1):
                value, rem = divmod(pivot*a[j][k]-a[j][i]*a[k][i], last)
                assert rem == 0
                a[j][k] = value
        last = pivot
    return True


def gram(data, masks):
    assert set(m for m,n,w in data) == set(masks)
    assert all(25*D < n < 81*D and w > 0 for _,n,w in data)
    assert len(set((m,n) for m,n,_ in data)) == len(data)
    weights = [w for _,_,w in data]
    cols = list(zip(*(row(m,n) for m,n,_ in data)))
    matrix = [[sum(a*b*w for a,b,w in zip(ci,cj,weights))
               for cj in cols[:j+1]] for j,ci in enumerate(cols)]
    return matrix, sum(weights)


def passes(matrix, mass, num):
    # Error margin 1e-15; target num * 1e-12.
    assert 72*10**15 < D*D*K and min(W[1:]) >= 1
    a = [[v*10**30 for v in r] for r in matrix]
    for i,w in enumerate(W):
        a[i][i] -= w*mass*((num*1000+1)*D*D*K)**2
    return positive(a)


def verify(name, masks, expected_rows, threshold):
    with Path(__file__).with_name(name).open(encoding='utf-8-sig') as f:
        data = []
        for r in csv.DictReader(f):
            mask, n, w = map(int, (r['mask'],r['x_numerator'],r['weight_units']))
            assert r['down'] == ';'.join(str(i+1) for i in range(9) if (mask>>i)&1)
            data.append((mask,n,w))
    assert len(data)==expected_rows
    obj, mass = gram(data,masks)
    print(name,'positions',len(data),'weight sum',mass,'masks',masks)
    assert passes(obj,mass,threshold)
    print('37 positive leading minors, guaranteed worst RMS >',str(threshold)+'e-12.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use normal Python: assertions must be enabled')
    verify('winning.csv',WIN,98,3963)
    verify('minimal37.csv',WIN,37,3839)
    verify('all-up.csv',(0,29,215),80,1999)
