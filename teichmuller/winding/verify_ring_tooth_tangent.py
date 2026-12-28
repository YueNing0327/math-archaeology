"""Finite-pole transport for first variations at a straight input.

All entries use integers (or reduction at the very end). See ring-tooth-tangent.md.
"""
from functools import lru_cache
from math import comb, prod
from fractions import Fraction as Q
from verify_ring_edge_depth_finite import bits, delta, extend, lifted, small_bracket, insert, require
from verify_ring_edge_span import encode
from verify_ring_edge_jets import generate


@lru_cache(None)
def tables(seed):
    if seed == 12:
        return delta(), 288
    if seed == 8:
        return small_bracket(5, 3), 18
    if seed == 10:
        return small_bracket(7, 3), 16
    raise ValueError(seed)


class Poles:
    """The first row of H is R,g,a. H_23=b. Residues modulo x(x-1)^r."""
    def __init__(self, r):
        self.r = r
        n = self.n = r+1
        self.zero = (0,)*n
        self.den = (0,)+self.factor(r)
        self.R = self.reduce((0,)*n+(1,))
        self.b = self.scale(self.factor(r-1), -1)
        self.basis = [(v,self.zero) for v in self.unit()] + [(self.zero,v) for v in self.unit()]
        # Multiply the first variation by r so there are no denominators.
        g = self.add(*(self.scale(self.reduce((0,)*(i+1)+self.factor(r-i)),
                                  r if i < r else -r*r) for i in range(r+1)))
        self.actual = self.add(self.scale(self.factor(r), r), self.scale(self.R, -1))
        self.vector = g+self.actual
        self.small = [self.base(v) for v in self.basis]
        self.velocity = [self.small_velocity(v, pair) for v, pair in zip(self.basis, self.small)]

    @staticmethod
    def factor(power):
        return tuple(comb(power, j)*(-1)**(power-j) for j in range(power+1))

    def unit(self):
        return [(0,)*i+(1,)+(0,)*(self.r-i) for i in range(self.n)]

    def add(self, *polys):
        out = [0]*self.n
        for poly in polys:
            for i, value in enumerate(poly):
                out[i] += value
        return tuple(out)

    def scale(self, u, c):
        return tuple(c*t for t in u)+(0,)*(self.n-len(u))

    def reduce(self, poly):
        out = list(poly)+[0]*max(0, self.n-len(poly))
        while len(out)>self.n:
            carry = out.pop()
            if carry:
                start = len(out)-self.n
                for i, x in enumerate(self.den[:-1]):
                    out[start+i] -= carry*x
        return tuple(out)

    def mul(self, a, b):
        prod = [0]*(2*self.n-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    prod[i+j] += x*y
        return self.reduce(prod)

    def numerator_to_laurent(self, num, length=12):
        # [x^-i] num(x)/(x (x-1)^r), i = 1,...,length.
        return [0]+[sum(c*comb(self.r-1+i+j-self.n,self.r-1)
                         for j, c in enumerate(num) if i+j>=self.n)
                    for i in range(1, length+1)]

    def base(self, v):
        # P_3 and Q_3, no U_1^3/3 correction here.
        g,a = (self.numerator_to_laurent(s,3) for s in v)
        r = self.r
        R2, R3 = comb(r+1,2), comb(r+2,3)
        diag = self.reduce([R3-r*R2, r*r-2*R2, r])
        b = self.reduce([-1, 2])
        out = []
        for c,h in ((-2,1),(1,-2)):
            pg = self.reduce([g[3]+c*R2*g[1]+h*r*g[2], r*g[1]-2*g[2], g[1]])
            pa = self.reduce([a[3]+c*R2*a[1]+h*(r*a[2]-g[1]), r*a[1]-2*a[2], a[1]])
            out.append((diag,b,pg,pa))
        return out

    def small_velocity(self, v, pair):
        (diag, b, pg, pa), (_, _, qg, qa) = pair
        g,a = v
        return (self.add(self.mul(self.R, pg),self.scale(self.mul(diag,g),-1))
                +self.add(self.mul(self.R,pa),self.scale(self.mul(qg,self.b),-1),
                          self.mul(g,b),self.scale(self.mul(diag,a),-1)))

    def seed(self, weight):
        table, _ = tables(weight)
        def columns(v):
            g,a = (self.numerator_to_laurent(s) for s in v)
            R = [comb(i+self.r-1,i) for i in range(13)]
            out = [[0]*weight for k in range(4)]
            for index, factor in enumerate(table):
                if factor:
                    runs = [len(t) for t in format(index, "0%db"%weight).split("1")]
                    for side in (0, 1):
                        extra = runs[0] if not side else runs[-1]
                        parts = runs[1:] if not side else runs[:-1]
                        # Each seed has depth at least 2.
                        l, k = parts[-2]+1, parts[-1]+1
                        m = factor
                        for i in parts[:-2]:
                            m *= R[i+1]
                        out[side*2][extra] += m*R[l]*g[k]
                        out[side*2+1][extra] += m*(R[l]*a[k]-int(k>1)*g[l])
            return tuple(self.reduce(t) for t in out)
        return tuple(columns(v) for v in self.basis)

    def step(self, state):
        next_state = []
        for (pg,pa,qg,qa), velocity in zip(state,self.velocity):
            wg = self.mul(self.R,pg)
            wa = self.add(self.mul(self.R,pa),self.scale(self.mul(qg,self.b),-1))
            changes = [self.numerator_to_laurent(v,3) for v in (wg,wa)]
            require(all(u[1]==0 for u in changes), "stationary U1")
            col = []
            for i, value in enumerate((pg,pa,qg,qa)):
                parts = [self.scale(c[i], u) for c,u in zip(state,velocity) if u]
                diag, b = self.small[0][0][:2]
                parts.append(self.mul(diag,value))
                if i%2:
                    parts.append(self.scale(self.mul(b,pg if i==1 else qg),-1))
                du = changes[i%2]
                parts.append(self.reduce([-du[3]-(1 if i<2 else -2)*self.r*du[2],2*du[2]]))
                col.append(self.add(*parts))
            next_state.append(tuple(col))
        return tuple(next_state)

    def read(self, state):
        return sum(a[1][0]*b for a,b in zip(state,self.vector))


def flatten(state):
    return tuple(entry for column in state for poly in column for entry in poly)


def state_relation(engine, seed, coefficients, predicted):
    # A vector identity (all state coordinates), not a fitted scalar recursion.
    state = engine.seed(seed)
    total = [0]*len(flatten(state))
    require(len(total) == 8*engine.n**2, "state size")
    factor = engine.r*tables(seed)[1]
    for j, c in enumerate(coefficients):
        for k, value in enumerate(flatten(state)):
            total[k] += c*value
        if j+1 < len(coefficients):
            require(Q(engine.read(state),factor) == predicted(j), ("initial",j))
            state = engine.step(state)
    require(not any(total), ("state identity",seed,engine.r))
    # For the predicted exponential-affine form, verify the value and slope.
    for offset in (0,1):
        require(sum(c*predicted(i+offset) for i,c in enumerate(coefficients))==0,
                "candidate solves recurrence")
    print("PASS: weight",seed,"r =",engine.r,"state dimension",len(total),
          "annihilator degree",len(coefficients)-1)


def formula(seed, r, j):
    if r==2:
        a,b = {8: (-Q(29,2),-Q(7,2)), 10: (-Q(897,16),-Q(205,16)),
               12: (Q(691,12),Q(691,36))}[seed]
        return 2**j*(a+b*j)
    require((seed,r)==(12,3),"quartic seed")
    return 7**j*(Q(111251,16)+Q(380741,336)*j)


def test_operators():
    for seed in (8,10,12):
        state_relation(Poles(2),seed,(0,0,-32,16,16,-8,-2,1),
                       lambda j:formula(seed,2,j))
    state_relation(Poles(3),12,(0,0,0,117649,-33614,-2401,1372,-49,-14,1),
                   lambda j:formula(12,3,j))


def literal(table, weight, scale, r):
    # Work with the actual summands and all admissible words in chronological order.
    def power(i,k):
        return comb(i+k-1,k)
    total = 0
    for word in range(1 << (weight-1),1 << weight,2):
        if not table[word]:
            continue
        blocks = format(word,"b").split("1")[1:]
        z,p,c = 1,0,0
        for block in blocks:
            k = len(block)+1
            h = power(r,k)
            g = sum(power(i,k) for i in range(1,r))-r*h
            z,p,c = z*h,z*r*g,z*(r*int(k==1)-h)-p*int(k>=2)
        total += table[word]*c
    return Q(total,scale*r)


def cross_checks():
    for seed in (8,10,12):
        table, scale = tables(seed)
        for j in range(3):
            if j:
                table = extend(table,seed+3*(j-1))
            for r in ((2,3) if seed==12 else (2,)):
                require(literal(table,seed+3*j,scale,r) == formula(seed,r,j),
                        ("direct variation",seed,r,j))
    # Different initial order at weight 13: [[partial5,partial3],partial5].
    left, scale = tables(8)
    right = lifted(5)
    values = [a-b for a,b in zip(insert(left,right,8,5),insert(right,left,5,8))]
    for j in range(2):
        if j:
            values = extend(values,13)
        require(literal(values,13+3*j,18*scale,2)==(-94-21*j)*2**j, "weight 13")
    print("PASS: direct word sums at weights 8 through 16 and 18.")


def original():
    for seed in (8,10,12):
        table, scale = tables(seed)
        @lru_cache(None)
        def read(word):
            return Q(table[bits(encode(word))],scale)
        first = generate(seed,reader=read,check_primitive=True)[0]
        cubic = first[(1,)*(seed-4)+(3,)]
        fourth = first[(1,)*(seed-5)+(4,)]
        require(cubic==formula(seed,2,0),("symbolic cubic",seed))
        if seed==12:
            require(4*cubic+fourth==formula(seed,3,0),"symbolic quartic")
        actual = sum(c*prod((1,0,35,245)[i-1] for i in monomial)
                     for monomial,c in first.items() if max(monomial)<=4)
        p = 5 if seed==12 else 7
        require(all(c.denominator%p for c in first.values()),"integrality")
        require(actual and (actual/35-cubic-7*fourth).numerator % p == 0,
                ("fixed quartic",seed))
        expected = {8: -1560300, 10: -Q(9829985585, 16), 12: Q(25012912456245, 32)}
        require(actual == expected[seed], ("original integral", seed))
        for m in (1, 2, 35):
            base = {1: 1, 3: 35, 4: 245}
            coeff = [None]
            for j in range(1,seed):
                airy = Q(comb(2*j,j),4**j)
                coeff.append(airy+(base.get(j,0)-airy)/(1+1225*m))
            deformed = sum(c*prod(coeff[i] for i in mono) for mono,c in first.items())
            difference = deformed-actual
            require(difference.numerator % 1225 == 0 and difference.denominator % 5
                    and difference.denominator % 7, ("near Airy", seed, m))
        print("PASS: original jet at weight",seed,"reads",actual)


def residue(q, p):
    return q.numerator*pow(q.denominator,-1,p)%p


def arithmetic():
    # The two terms have the same geometric ratio modulo 5.
    for j in range(105):
        q=-27*formula(12,2,j)+7*formula(12,3,j)
        require(residue(q,5)==pow(2,j,5),("main",j))
        require(residue(formula(8,2,j),7)==3*pow(2,j,7)%7,("second",j))
        require(residue((-94-21*j)*2**j,7)==4*pow(2,j,7)%7,("third",j))
    require(residue(formula(10,2,0),7)==3,"weight ten")
    print("PASS: nonzero residue formulas.")


if __name__=="__main__":
    test_operators()
    cross_checks()
    arithmetic()
    original()
