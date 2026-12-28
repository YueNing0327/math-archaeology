"""Uncentered spectral budget, eight discounted axes, all signs/positions."""
from pathlib import Path
import sys, json
from fractions import Fraction as Q

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import spectral as solver
from verify_correlation import require


def parameters():
    proposal = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    prices = proposal['weights']
    h = proposal['h']
    require(type(h) is int and h > 0 and solver.F == 10**12)
    require(len(prices) == 9 and all(type(a) is int and a > 0 for a in prices))
    require(solver.P == prices[0] == 10**20 and prices[1]+8 < prices[0])
    require(all(a >= b for a,b in zip(prices, prices[1:])))
    return proposal, Q(h, 10**9)**2, [Q(a, solver.P) for a in prices]


def check():
    proposal, budget, prices = parameters()
    nodes = [j*solver.K for j in range(129)]
    axes = proposal['axes']
    require(len(axes) == 8 and all(len(row) == 129 and
            all(type(v) is int for v in row) for row in axes))
    raw = [[solver.sample(a,b) for a in nodes] for b in nodes]
    frame = solver.axis_vectors(axes, raw)
    w = [solver.P]+[x+1 for x in proposal['weights'][1:]]
    data = dict(count=9, interval=[0,128], nodes=nodes, w=w, h=proposal['h'])
    h, depth = solver.uniform(data, frame)
    require((1000*h)**2 == budget)
    print('128 continuous cells, depth', depth)
    print('Upper square (scaled by 1e6):', budget)


if __name__ == '__main__':
    check()
