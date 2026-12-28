"""Two projected spectral budgets on the continuous curve. No floats."""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from spectral import (P, Z, D, K, SCALE, R, dot, axis_vectors, sample, CONTROLS,
                        REST, subdivide, require)

ANCHORS = (0, 8, 24, 43, 63, 84, 103, 120, 128)
T = 10**15


TABLES = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))


def budget(index):
    row = TABLES[index]
    w,h = row['roots'],row['h']
    require(type(h) is int and 0 < h and len(w)==9)
    require(w[0]==T and all(type(x) is int and x>0 for x in w))
    require(all(a>=b for a,b in zip(w,w[1:])))
    # Weighted frame Gram lower bound: every eigenvalue loses at most this ratio.
    return Q(h,10**9)**2/(1-Q(9,P)), [Q(x,T)**2 for x in w]


def check(index):
    proposal = TABLES[index]
    w = proposal['roots']
    axes = proposal['axes']
    require(len(w) == len(axes) == 9 and max(w) == T and min(w) > 0)
    require(all(type(v) is int for v in w))
    require(all(len(row) == 9 and all(type(v) is int for v in row) for row in axes))
    require((P, K, D, R) == (10**20, 10**6, 10**38, 12))
    gram = [[sample(i*K, j*K) for j in ANCHORS] for i in ANCHORS]
    frame = axis_vectors(axes, gram)
    # components scaled by D*T, before correcting kernel/floor errors
    data = []
    for i in range(129):
        row = [sample(i*K, j*K) for j in ANCHORS]
        data.append([r*(dot(row, v)//Z) for r, v in zip(w, frame)])
    h = Q(proposal['h'], 10**12)
    # Component errors < 200001 / D, absorbed before the Euclidean norm.
    limit = (h-2*REST)*D*T
    require(limit > 0)
    def cell(rows, den, cols, depth):
        for row in rows:
            margin = limit*den-3*200001*T*sum(map(abs, row))
            values = [dot(row, c) for c in cols]
            if margin <= 0 or dot(values, values)*margin.denominator**2 > margin.numerator**2:
                if depth >= 15:
                    raise ValueError(('refine target', degree, depth))

                return max(cell(block, den*2**(R-1), cols, depth+1)
                           for block in subdivide(rows))
        return depth

    deepest = 0
    for degree in range(128):
        pos = min(max(0, degree-R//2+1), 129-R)
        cols = list(zip(*data[pos:pos+R]))
        deepest = max(deepest, cell(CONTROLS[degree-pos], SCALE, cols, 0))

    A, W = budget(index)
    require(A < Q(54,10))
    print('Budget',index,'depth',deepest,'ceil x1e9:', -(-A*10**9//1))


if __name__ == '__main__':
    require(len(TABLES) == 2)
    for j in range(len(TABLES)):
        check(j)
