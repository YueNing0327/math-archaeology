"""Five-hole (m+n)*k board. Exact rational arithmetic, Python 3.11+.

Run python -B verify_sum_product.py or python -B verify_sum_product.py 9 3 5 7.
The solver sees signed centers, radii, a fixed readout circle and scale only.
It does not solve a PDE. See sum-product.md for the analytic comparison
that proves the tree's integer decisions apply to the actual circular domain.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


HALF = F(1, 2)
QUARTER = F(1, 4)
ELL = F(5, 6)
NAMES = ("0", "1", "2", "3", "O")


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def uniform_checks():
    """Rational upper and lower envelopes for the proof; H>=2."""
    h = F(2)
    qmin = 1024*h*h
    pmin = 8192*h*h*qmin
    # For upper estimates we may use Q>=1024 H^2, P>=8192*1024 H^4.
    require(h*h/pmin < F("1e-6"), "small H^2/P")
    require(F(1, 1024)+1/(32768*h) < F(1, 900), "H P a")
    require(F(1, 16)+F(1, 900) < F(".064"), "P E_m")
    require(1/(16*8192*h*h)+(QUARTER+1/(128*h))/2 < QUARTER, "Q w error")
    require(QUARTER-1/(4*qmin) > F(".249")
            and QUARTER+1/(128*h) < F(".255"), "Q w")
    require(QUARTER-F(".064")/pmin > F(".249")
            and QUARTER/(1-1/(8192*h*h)-h/pmin) < F(".251"), "P v1")
    require(QUARTER-1/(128*h) > F(".245")
            and F(1,128)-F(1,4092)-F(".064")*h/pmin > F(".007"), "P(v1-v2)")
    require(1/(32768*h*h)+F(1,128) < F(".008")
            and F(".245")-1/(32768*h*h) > F(".24"), "P(z+v3), P(v2-z)")
    require(ELL-F(".251")/pmin > F(3,4)+F(".01") and
            F(".007")*h > F(1,1024) and
            F(".008") < F(1,8) < F(".245"), "positive depth steps")
    # e^(-128T) <= T^-128, so T*Delta <= 10^6 * 2^17 * T^-123.
    tiny = F(1, 2**128)
    eps = F("1e-20")
    require(10**6 * 2**17 * 2**5 * tiny < eps and
            100*eps < 16 and 2*eps < F(1,8192), "Delta and margin")
    require(1-3*tiny > QUARTER and 4*tiny < QUARTER and
            128-3 > 64 and 2**17 == 128*1024, "collars and current cap")
    require(2*5*1024+QUARTER < 11000 and 128/(1-tiny) < 129 and
            288*11000+10240 < 10**6*4, "Cauchy correction")
    require(5*1024*2/(1-2*tiny) < 20000 and
            20000+10240+6144 < 40000 and
            40000*tiny < 16 and HALF-8192*2*tiny > F(1,3), "last scale")
    # Gate residuals and the two one-unit interventions.
    shift = (1/(16384*h)+1/(4096*h)+F(2,128)+F(1,900)+F(1,4092))
    require(shift < F(".018") and
            F(".249")/2-shift > F(".10") and F(".255")/2+shift < F(".15"),
            "X2 interior")
    require(F(".15")-F(".249") < F("-.09") and
            F(".15")+F(".255")+QUARTER/(8192*h*h) < F(".41"), "X2 intervention")
    require(2/F(1024)/pmin+(1+2*h*h/pmin)/128 < F(".01"),
            "unconstrained output")
    require(F(".24")*1024 > 245 and F(".24")*1024/8 > 30
            and 2+QUARTER*1024+QUARTER < 259, "forced shift")
    require(F(".252")/pmin+(1+259*h*h/pmin)/128 < F(".01"),
            "constrained output")


@dataclass(frozen=True)
class Board:
    """Fixed fabrication constants. None depends on m, n or k."""
    D: int
    H: int
    Q: F
    P: int
    T: int
    L: int
    A: F
    e: F
    c: F
    beta: F
    z: F
    a: F
    w: F

    @classmethod
    def make(cls, D):
        require(isinstance(D, int) and D >= 1, "D must be positive")
        H = D+1
        Q = 1024*H**2+HALF
        P = 8192*H**2*Q
        require(P.denominator == 1, "integer offset")
        P = int(P)
        T = H**2*P
        L = 2**17*T**2
        A = QUARTER-F(1,128*H)
        e, c, beta = F(1,16*P), F(1,1024*H*P), F(1,8*H)
        z = (Q*A-F(1,16))/P**2
        w = (HALF-e-A)/(Q+HALF)
        require(0 < P*z < F(1,32768*H**2) and
                0 < P*(z+c) < F(1,900*H) and
                abs(Q*w-(HALF-A)) < 1/(4*Q), "fixed constants")
        return cls(D,H,Q,P,T,L,A,e,c,beta,z,c+z,w)

    def input_one(self, m):
        return (QUARTER-self.e-self.a*m)/(self.P-self.Q-m)

    def input_two(self, n):
        return (self.Q*self.A/self.P-self.a*n)/(self.Q-n)

    def input_three(self, k):
        return self.c/(k+self.beta)

    def geometry(self, m, n, k):
        require(all(isinstance(i,int) and 0 <= i <= self.D for i in (m,n,k)), "input range")
        # Each center is a signed sum of exp(-depth*L), in order 0,1,2,3,O.
        base = ((HALF,1),)
        centers = ((), base+((ELL-self.input_one(m),1),),
                   base+((ELL-self.input_two(n),1),),
                   base+((ELL-self.z-self.input_three(k),-1),), base)
        radii = (F(1), ELL, ELL+self.w, ELL-self.z, ELL-self.z)
        return Geometry(self.L, self.T, centers, radii, ELL-F(1,8*self.P))


@dataclass(frozen=True)
class Geometry:
    L: int
    T: int
    centers: tuple
    radii: tuple
    loop_depth: F

    @property
    def margin(self):
        return F(1,8192*self.T)

    @property
    def slack(self):
        # Upper bound on 2*Delta/L, not the actual tiny exponential.
        return F(2,10**20*self.T*self.L)


def subtract(x, y):
    seq = dict(x)
    for depth, coeff in y:
        seq[depth] = seq.get(depth,0)-coeff
    return sorted((d,c) for d,c in seq.items() if c)


def hierarchy(g):
    step = F(128*g.T,g.L)
    matrix = [[None]*5 for _ in NAMES]
    directions = {}
    for i in range(5):
        matrix[i][i] = g.radii[i]
        for j in range(i):
            terms = subtract(g.centers[i],g.centers[j])
            require(1 <= len(terms) <= 2 and all(abs(f)==1 for _,f in terms), "center scales")
            if len(terms)==2:
                require(terms[1][0]-terms[0][0] >= step, "log separation")
            matrix[i][j] = matrix[j][i] = terms[0][0]
    for i in (1,2,3):
        (depth,direction), = subtract(g.centers[i],g.centers[4])
        directions[i] = direction
    t = tuple(matrix[i][4] for i in range(4))
    require(all(matrix[i][j]==t[i] for i in range(4) for j in range(i+1,5)), "chain")
    require(all(b-a >= step for a,b in zip(t,t[1:])) and
            min(g.radii)-t[-1] >= step and max(g.radii)<2 and
            2*t[0]-t[-1]>=step and 2*t[0]==g.radii[0], "physical scales")
    require(g.loop_depth-t[2]>=step and t[3]-g.loop_depth>=step, "fixed contour")
    require(g.T>=4 and g.L==2**17*g.T**2 and g.slack < g.margin,
            "error transfer")
    return matrix,t,directions


def values(matrix, p):
    return tuple(sum(a*b for a,b in zip(row,p)) for row in matrix)


def half_interval(lo, hi):
    return ceil(lo-HALF)+HALF, floor(hi-HALF)+HALF


def oriented(p):
    # Proof convention p0<0. Return complementary windings with n0=1.
    require(all((HALF-v).denominator==1 for v in p), "half periods")
    return tuple(int(HALF-v) for v in p)


def check_reference(g, matrix, p, gap=None):
    if gap is None:
        gap = g.margin
    x = values(matrix,p)
    require(sum(p)==p[0]==-HALF and x[0]==-HALF and
            max(map(abs,p))<=1024*g.T, "period bound")
    require(all(-HALF+gap <= y <= -gap for y in x[1:]), "model has slack")
    require(p[1]<0 and p[2]<0 and p[3]>0, "positive anchor gain")
    return x


def solve(g):
    """Derive the gate choices before looking at the input labels."""
    matrix,t,sign = hierarchy(g)
    cap = 1024*g.T
    width = HALF+g.slack
    # Bound the total and isolated currents by the first two edge lengths.
    require(HALF <= width/t[0] < 3*HALF and
            HALF <= width/(g.radii[0]-t[0]) < 3*HALF, "half-grid root")
    p = [-HALF]
    totals = [s for s in (-HALF, HALF)
              if abs(t[0]*s+(t[1]-t[0])*(s-p[0])) <= width]
    require(totals == [-HALF], "net outer cluster")
    node = totals[0]*t[0]
    path = [node+(g.radii[0]-t[0])*p[0]]
    pending = totals[0]-p[0]
    gates = []
    for i in (1,2,3):
        node += pending*(t[i]-t[i-1])
        step = g.radii[i]-t[i]
        lo = max(-cap, pending-(4-i)*cap, (-width-node)/step)
        hi = min(cap, pending+(4-i)*cap, (g.slack-node)/step)
        low, high = half_interval(lo, hi)
        require(low-1 < lo <= low <= high <= hi < high+1, "projected choices")
        choice = low if sign[i] > 0 else high
        gates.append((NAMES[i], low, high, choice))
        path.append(node+step*choice)
        p.append(choice)
        pending -= choice
    p.append(pending)
    path.append(node+(g.radii[4]-t[3])*p[4])
    x = check_reference(g,matrix,p)
    require(tuple(path)==x, "path sums vs direct matrix")
    for i in (1,2,3):
        alt = list(p)
        alt[i] -= sign[i]
        alt[4] += sign[i]
        y = values(matrix,alt)
        require(y[:i]==x[:i] and
                (y[i]<-HALF-g.margin if sign[i]>0 else y[i]>g.margin),
                "next preferred current ruled out")
    return tuple(p), x, gates


def constrained(g, p, x):
    """Force the suffix current up or down one. Use the matrix, not the output formula."""
    matrix,t,_ = hierarchy(g)
    S = p[3]+p[4]
    w2 = g.radii[2]-t[2]
    v3 = g.radii[3]-t[3]
    require(g.radii[3] == g.radii[4], "common terminal depth")
    # S+1, with p1 at its minimum. Any extra unit paid by p1 makes X2 lower.
    plus = list(p)
    plus[2] -= 1
    plus[4] += 1
    xplus = values(matrix,plus)
    require(xplus[2]==x[2]-w2 and xplus[2]<-HALF-g.slack
            and matrix[2][1]-matrix[2][2]<0, "S+1 exceeds the budget")
    # S-1. Read the extrapolated potential by eliminating p_O from X3.
    minus = list(p)
    minus[2] += 1
    minus[4] -= 1
    xminus = values(matrix,minus)
    require(xminus[2]==x[2]+w2 and
            xminus[3]+v3*minus[4] == x[3]+v3*p[4]-(g.radii[3]-t[2]),
            "one-unit transfer")
    y = -(xminus[3]+v3*minus[4])/v3

    def force_output(j):
        alt = list(minus)
        alt[4] = HALF-j
        alt[3] = S-1-alt[4]
        yalt = values(matrix,alt)
        require(yalt[3]==v3*(j-y-HALF), "constrained X3")
        return alt,yalt

    lower = floor(y)
    alt, _ = force_output(lower)
    check_reference(g,matrix,alt)
    upper = floor(y+HALF+g.slack/v3)
    require(lower <= upper <= lower+1, "intervention window")
    require(force_output(upper+1)[1][3]>g.slack, "intervention upper exclusion")
    gap = F(1, g.L)
    require(g.slack < gap and abs(y-lower-HALF)*v3 > gap, "sharp constrained margin")
    nearest = floor(y+HALF)
    check_reference(g,matrix,force_output(nearest)[0],gap=gap)
    require(force_output(nearest+1)[1][3]>gap, "nearest excluded successor")
    return y,nearest,nearest


def verify(board, m, n, k):
    g = board.geometry(m,n,k)
    p,x,gates = solve(g)
    winding = oriented(p)
    # Only now use the expected arithmetic and the symbolic margin identities.
    j = m+n
    P,Q,H = board.P,board.Q,board.H
    require(winding==(1,HALF+P-Q-m,HALF+Q-n,1-P+j-j*k,j*k), "winding vector")
    require(winding[3]+winding[4]+P-1==j and p[3]+p[4]==P-j,
            "fixed two-hole contour")
    v1 = board.input_one(m)
    v2 = board.input_two(n)
    v3 = board.input_three(k)
    I = P-Q-m
    require(P*(v1-v2)>F(".007")/H and P*(board.z+v3)<F(".008") and
            P*(v2-board.z)>F(".24"), "relative scales")
    require(x[1]+HALF==board.e+board.a*m and
            F(".10")<Q*(x[2]+HALF)<F(".15"), "first two gates")
    y0 = -board.e-board.a*m-I*v2+(v2-board.z)*(p[3]+p[4])
    require(y0==-board.c*j and x[3]==y0-v3*p[4] and
            x[3]==-v3*(HALF+j*board.beta) and x[4]==y0-v3*p[3], "relay")
    y,lo,hi = constrained(g,p,x)
    q0 = 2048*H**2+1
    numerator = (8*H*k+1)*(1024*H**2*(q0-2*n)*j+
                 q0*(32*H-1)*(8192*H**2-1)+16*H-2048*H**2*n)
    denominator = 8192*H**3*(q0-2*n)
    require(numerator%2 and denominator%4==0 and y==F(numerator,denominator)
            and g.L*v3 > 64*H*denominator, "constrained parity certificate")
    require(y==j*(k+board.beta)+(v2-board.z)/v3 and
            0<y<259*H**2 and lo-j*k>=245*H*k+30, "constrained response")
    return g,winding,gates,(lo,hi)


def report(D, m, n, k):
    board = Board.make(D)
    g,winding,gates,pinned = verify(board,m,n,k)
    print(f"D={D}, m={m}, n={n}, k={k}, P={board.P}, L={board.L}")
    print("Order:", NAMES, "centers: 0, R+d1, R+d2, R-d3, R")
    print("Exact -log(radii):", tuple(str(g.L*r) for r in g.radii))
    print("Exact -log(R,d1,d2,d3):",
          tuple(str(g.L*r) for r in hierarchy(g)[1]))
    print("Exact -log(fixed readout radius):",g.L*g.loop_depth)
    for name,lo,hi,choice in gates:
        print(f"  Gate {name}: p in [{lo}, {hi}] step 1 -> {choice}")
    print("Windings after orientation (n_0=1):",winding)
    print("Fixed contour raw winding:",winding[3]+winding[4])
    print("Sum:",winding[3]+winding[4]+board.P-1, "output:",winding[4])
    print("Forcing S+1 exceeds L/4. Forcing S-1 bounds output by:",pinned)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=int, nargs="*", metavar="integer",
                        help="optional D m n k, with D>=1 and 0<=m,n,k<=D")
    args = parser.parse_args()
    if args.inputs and (len(args.inputs)!=4 or args.inputs[0]<1 or
                        any(v<0 or v>args.inputs[0] for v in args.inputs[1:])):
        parser.error("expected D m n k with D>=1 and 0<=m,n,k<=D")
    uniform_checks()
    print("PASS: rational bounds for all ranges.")
    if not args.inputs:
        for D in (1,2,3,5,10,20,10**6):
            board = Board.make(D)
            axis = range(D+1) if D<=10 else (0,1,D//2,D)
            for m,n,k in product(axis,repeat=3):
                verify(board,m,n,k)
            label = "all" if D<=10 else "sampled"
            print(f"PASS D={D}: {label} {len(axis)**3} inputs, both interventions.")
    report(*(args.inputs or (9,3,5,7)))
    print("PASS: conditional on the analytic estimates in sum-product.md.")


if __name__ == "__main__":
    main()
