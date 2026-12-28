"""Ports for any bipartite multigraph. See ports.md. Python 3.11+, standard library.

Ports(left, right, edges, U) accepts integer or Fraction heights. Each entry
of edges is (x, y, height), x,y zero-based; the edge ID e is one-based.
No expansion of the scaled polynomial is required.
"""
from decimal import Decimal
from fractions import Fraction as Q
from functools import cached_property
from itertools import combinations
from math import ceil, lcm

if __package__:
    from . import cluster
else:
    import cluster


def _number(value):
    """Lossless decimal integers or n/d. Decimal handles long integers locally."""
    value = Q(value)
    digits = str(Decimal(value.numerator))
    return digits if value.denominator == 1 else digits+'/'+str(Decimal(value.denominator))


class Ports:
    def __init__(self, left, right, edges, U):
        if any(type(x) is not int or x < 1 for x in (left, right)):
            raise ValueError("left and right must be positive integer vertex counts")
        self.L, self.R = left, right
        self.U = Q(U)
        self.edges = tuple((x, y, Q(z)) for x, y, z in edges)
        self.m = m = len(self.edges)
        if not m:
            raise ValueError("at least one edge required")
        for x, y, z in self.edges:
            if not (type(x) is int and 0 <= x < left and type(y) is int and 0 <= y < right):
                raise ValueError("edge vertex outside the zero-based ranges")
            if abs(z) > self.U:
                raise ValueError("height outside [-U,U]")
        self.p, self.q = (left-1).bit_length(), (right-1).bit_length()
        self.r = self.p+self.q
        self.N = 1 << self.r
        self.B = 8*self.N*(m+1)**2
        self.d = self.r+4*m+1
        self.n = self.d-1
        self.D = self.U+5
        self.T = 16*self.d*(self.D+(self.B << self.n))
        self.R0 = 64*self.T
        if self.R0.denominator == 1:
            self.R0 = int(self.R0)
        if self.T.denominator == 1:
            self.T = int(self.T)

    @cached_property
    def bound(self):
        return self.R0**(11*self.d)

    @cached_property
    def H_min(self):
        return ceil(4*self.m*(1+self.U+self.bound))

    @cached_property
    def M(self):
        # At most a factor 4 and the denominators of D and E per edge.
        result = 4**self.m
        for _, _, height in self.edges:
            result *= lcm(height.denominator, self.D.denominator)
        return result

    def _edge(self, e):
        if type(e) is not int or not 1 <= e <= self.m:
            raise ValueError("station ID must be in [1,m]")
        return self.edges[e-1]

    @cached_property
    def _real(self):
        # The first 2*r roots represent the bits. Four fillers and the anchor
        # are not selected; the other fillers belong to all stations.
        real = [1+(-1 if i < self.p else 1)*(self.B << i)+(bit << i)
                for i in range(self.r) for bit in (0, 1)]
        real.extend(1+(self.B << i) for i in range(self.r, self.n))
        return tuple(real + [1])

    def station(self, e):
        """Indices of factors forming Q, zero-based in target_factors()."""
        x, y, _ = self._edge(e)
        bits = x+(y << self.p)
        rows = tuple(2*i+((bits >> i) & 1) for i in range(self.r))
        fill = tuple(range(2*self.r, 2*self.r+4*self.m-4))
        pair = len(self._real)+2*(e-1)
        return rows+fill+(pair, pair+1)

    def _nodes(self, e):
        x, y, height = self._edge(e)
        reals = [self._real[i] for i in self.station(e)[:-2]]
        offset = self.N-x-(y << self.p)
        a = self.N*e
        b = Q(offset, 2)-a
        return reals, a, b, height

    def _square(self, reals, a, b, height, first):
        return self.D+height+Q(sum((x-1)**2 for x in reals), 2)+a*a+b*b-first*first

    def target_factors(self):
        """The ordered monic factors of g in ascending powers of u."""
        factors = [(-x, 1) for x in self._real]
        for e in range(1, self.m+1):
            reals, a, b, height = self._nodes(e)
            square = self._square(reals, a, b, height, 1)
            factors.extend((((1+a)**2+1, -2*(1+a), 1),
                            ((1+b)**2+square, -2*(1+b), 1)))
        return tuple(factors)

    def export(self, H=None, stations=None):
        """JSON-ready compact representation. The (small) IDs and degrees are ints."""
        if H is None:
            H = self.H_min
        if type(H) is not int or H < self.H_min:
            raise ValueError("use an integer H >= model.H_min")
        if stations is None:
            stations = range(1, self.m+1)
        return {
            "degree": 2*self.d, "d": self.d, "H": _number(H), "M": _number(self.M),
            "F": "M*t**(2*d)*g(H/t), g is the product of all listed factors",
            "unit": "M*H**(2*d-3)",
            "factor_rule": "ascending powers of u, exact decimal integers or numerator/denominator",
            "factors": [[_number(c) for c in f] for f in self.target_factors()],
            "station_rule": "e starts at 1; entries are zero-based indices of factors of Q; P=g/Q",
            "matrix_rule": "K[d-i,d-j]=M*H**(i+j)*(P[i]*Q[j]+Q[i]*P[j])/2 with Q[d]=0",
            "stations": {str(e): list(self.station(e)) for e in stations},
        }


def _arc_tags(factors, selected):
    # At -infinity monic odd g is negative; the first finite interval is positive.
    roots = sorted((-f[0], i in selected) for i, f in enumerate(factors) if len(f)==2)
    bits = [selected for _, selected in roots]+[True]  # Q contains infinity
    assert len(bits)%2 == 0
    return tuple(tuple(bits[i] != bits[(i+1)%len(bits)] for i in range(j, len(bits), 2))
                 for j in (0, 1))


def _check_all_partitions(model, level):
    """Exhaust all finite factors of degree n in the small models."""
    factors = model.target_factors()
    reals = [(i, -f[0]) for i, f in enumerate(factors) if len(f)==2]
    others = [(i, -f[1]) for i, f in enumerate(factors) if len(f)==3]
    allowed = {frozenset(model.station(e)) for e in range(1, model.m+1)}
    total = 0
    # Summing over real subsets once keeps the test small; entries are exact integers.
    for k in range(len(others)+1):
        size = model.n-2*k
        if not 0 <= size <= len(reals):
            continue
        options = {}
        for subset in combinations(others,k):
            total_offset = sum(int(c) for _, c in subset)
            options.setdefault(level-total_offset, []).append([i for i, _ in subset])
        for chosen in combinations(reals, size):
            total += sum(map(len, options.values()))
            for choice in options.get(sum(c for _, c in chosen), []):
                allowed.remove(frozenset(choice+[i for i, _ in chosen]))
    assert not allowed
    return total


def _check_interpolation(model, g, e, f, s, S, E):
    """Check interpolated nodes, including passage through a third root."""
    old, new = model._nodes(e), model._nodes(f)
    nodes = [x+s*(y-x) for x,y in zip(old[0], new[0])]
    a, b, height = [x+s*(y-x) for x,y in zip(old[1:], new[1:])]
    u = 1+s*(1-s)
    v2 = model._square(nodes, a,b,height,u)
    assert u > 1 and v2 > 1 and a-b >= 1
    assert all(abs(x-y)>=1 for x,y in combinations(nodes, 2))
    x1, y1, _ = model._edge(e)
    x2, y2, _ = model._edge(f)
    assert x1 == x2 or y1 == y2
    sign = 1 if y1 == y2 else -1
    for x, c, d in zip(nodes, old[0], new[0]):
        value = cluster.at(g,x)
        assert (value == 0 if c == d else sign*value > 0)
    up = [(1+a)**2+u*u, -2*(1+a), 1]
    down = [(1+b)**2+v2, -2*(1+b), 1]
    assert any(cluster.remainder(g, up))
    modulus = cluster.multiply([cluster.polynomial(nodes), up, down])
    assert -modulus[-2] == S and modulus[-3] == E+height
    return not any(cluster.remainder(g, down))


def _check_export(model, g):
    data = model.export()
    H = int(Decimal(data["H"]))
    assert H == model.H_min and int(Decimal(data["M"])) == model.M
    assert all(Q(c*model.M).denominator == 1 for c in g)
    assert [list(map(Q, f)) for f in data["factors"]] == [list(f) for f in model.target_factors()]
    d = model.d
    selected = data["stations"]["1"]
    fac = [list(map(Q,f)) for f in data["factors"]]
    p = cluster.multiply([f for i,f in enumerate(fac) if i not in selected])
    q = cluster.multiply([fac[i] for i in selected])+[0]
    assert len(p) == len(q) == d+1
    actual = [0]*(2*d+1)
    power = [H**i for i in range(2*d+1)]
    for i in range(d+1):
        for j in range(d+1):
            actual[2*d-i-j] += model.M*power[i+j]*(p[i]*q[j]+p[j]*q[i])/2
    assert actual == [0]+[model.M*c*power[i] for i,c in enumerate(g)][::-1]


def verify(model):
    factors = model.target_factors()
    g = cluster.multiply(factors)
    d, n = model.d, model.n
    assert len(g)==2*d and g[0] and g[-1]==1
    assert len(set(factors)) == len(factors)
    assert all(c[1]**2 < 4*c[0] for c in factors if len(c)==3)
    tags = {}
    S = E = None
    for e in range(1, model.m+1):
        selected = model.station(e)
        q = cluster.multiply([factors[i] for i in selected])
        p = cluster.multiply([f for i, f in enumerate(factors) if i not in selected])
        assert len(q)==d and len(p)==d+1 and cluster.times(p,q)==g
        if S is None:
            S, E = -q[-2], q[-3]-model._edge(e)[2]
        assert S == -q[-2] and E + model._edge(e)[2] == q[-3]
        matrix = cluster.sym(p, q, d+1)
        assert cluster.read(matrix) == g+[0]
        assert matrix[n*(d+1)+n] == g[2*n]+S
        assert matrix[d*(d+1)+n-2] == q[-3]*Q(1,2)
        assert matrix[n*(d+1)+n-1] == (g[2*n-1]-q[-3])*Q(1,2)
        tags[e] = _arc_tags(factors, selected)
    connections = checks = crossings = 0
    for e, f in combinations(tags, 2):
        x, y, _ = model._edge(e)
        X, Y, _ = model._edge(f)
        assert (tags[e][0]==tags[f][0]) == (y==Y)
        assert (tags[e][1]==tags[f][1]) == (x==X)
        if x == X or y == Y:
            connections += 1
            for s in (Q(1,3), Q(1,2), Q(2,3)):
                crossings += _check_interpolation(model, g, e, f, s, S, E)
                checks += 1
    print(f"{model.L} x {model.R}, {model.m} stations: {connections} adjacencies, "
          f"{checks} interior checks ({crossings} third-root hits).")
    if model.m <= 3:
        count = _check_all_partitions(model, S)
        print(f"  Isolated the exact layer among {count} partitions; checked scaled reversal.")
        _check_export(model, g)
    return crossings


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    verify(Ports(1, 1, [(0,0,0)], 0))
    verify(Ports(1, 1, [(0,0,-1), (0,0,-1)], 1))
    verify(Ports(3, 2, [(0,0,-2), (2,1,Q(1,3))], Q(8,3)))
    # At the midpoint 1 -> 3 the lower complex pair hits the pair of station 2,
    # while the raised upper pair still has nonzero g. B=512 here.
    assert verify(Ports(1, 3, [(0,0,0), (0,1,512-Q(9,16)), (0,2,0)], 512)) > 0
    verify(Ports(3, 3, [(0,0,0), (1,0,-1), (1,1,3), (1,1,3), (1,2,2), (2,2,-1)], 3))
