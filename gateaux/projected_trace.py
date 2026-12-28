"""Nine-dimensional projected inverse trace on the continuous curve. No floats."""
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


def check():
    proposal = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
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
    h = Q(73390, 10**8)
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
    lower = (1-Q(9, P))*sum(w)/(T*h*1000)
    require(lower > Q(2053, 1000))
    print('128 intervals; depth', deepest, 'h', h)
    print('Inverse trace square root (scaled x1000 vectors), floor x1e6:',
          lower*10**6//1)
    return lower


if __name__ == '__main__':
    check()
