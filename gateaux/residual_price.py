"""Nine-anchor indefinite majorant for the full curve; integer/rational, Python 3.10+."""
import json
import sys
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify_secants import G, D, FULL, require, positive_inverse, products, dot
from spectral import SCALE, R, REST, CONTROLS, subdivide

S = 10**22
RATE = 1000
PRICE = 6
ETA = Q(PRICE, RATE)
LIMIT = Q(195, 10**9)
DEN = RATE*S*D**2


def upper_grid():
    require(FULL == (0, 8, 24, 43, 63, 84, 103, 120, 128))
    require(D == 10**38 and len(G) == 129 and R == 12)
    X = [[row[i] for i in FULL] for row in G]
    K = [[X[i][j]+10000*(i == FULL[j]) for j in range(9)] for i in FULL]
    inv = positive_inverse([[Q(a, D) for a in row] for row in K])
    U = [[round(S*v)-9*(i == j) for j, v in enumerate(row)]
         for i, row in enumerate(inv)]
    F = products(products(X, U), X)
    return [[(G[i][j]+10000*(i == j))*D*S*RATE-(RATE+PRICE)*F[i][j]
             for j in range(129)] for i in range(129)]


def check():
    H = upper_grid()
    axes = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    require(len(axes) == 9 and all(len(row) == 129 and
                                 all(type(x) is int for x in row) for row in axes))
    links = products(H, axes)
    normal = products(axes, list(zip(*links)))
    inv = positive_inverse([[Q(-x) for x in row] for row in normal])
    den = lcm(*(v.denominator for row in inv for v in row))
    J = [[int(v*den) for v in row] for row in inv]

    # PSD lift on the stencil, kept at common scale DEN*den.
    X = products(links, J)
    lifted = {}
    for i in range(129):
        for j in range(max(0, i-R+1), i+1):
            lifted[i, j] = lifted[j, i] = den*H[i][j]+dot(X[i], links[j])
    # The tail of the true quadratic form costs at most (4+REST)*REST.
    price = LIMIT-(4+REST)*REST
    require(price > 0 and 0 < ETA < 1)
    cap = price*DEN*den
    def cell(rows, scale, start, depth):
        for row in rows:
            value = sum(a*sum(b*lifted[start+i, start+j] for j, b in enumerate(row))
                        for i, a in enumerate(row))
            require(value >= 0)
            if value*cap.denominator > scale**2*cap.numerator:
                if depth >= 12:
                    raise ValueError(('too high in cell', index,
                                      float(Q(value, DEN*den*scale**2)*10**6)))
                return max(cell(part, scale*2**(R-1), start, depth+1)
                           for part in subdivide(rows))
        return depth
    depth = 0
    for index in range(128):
        start = min(max(0, index-R//2+1), 129-R)
        depth = max(depth, cell(CONTROLS[index-start], SCALE, start, 0))
    print('Negative subspace dimension:', len(axes))
    print('128 intervals; deepest split:', depth)
    print('Residual squared (scaled x1000 vectors) <=', LIMIT*10**6, '+', ETA, '* z^2')
    return LIMIT*10**6, ETA


if __name__ == '__main__':
    check()
