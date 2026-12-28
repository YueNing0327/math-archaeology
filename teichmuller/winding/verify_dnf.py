"""Compile an OR of ANDs into a fixed cascade-depth.md section 5 layout.
Only signed single-variable displacements are supplied at run time.
Python 3.11+, standard library.  Example: python -B verify_dnf.py
"""
from itertools import product


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def compile_dnf(clauses):
    """Each literal is a signed 1-based input number. Use a nonempty DNF."""
    clauses = tuple(tuple(row) for row in clauses)
    require(clauses and all(clauses) and all(isinstance(x, int) and x != 0
            for row in clauses for x in row), "empty clause or invalid literal")
    N = sum(2*len(row)+1 for row in clauses)+1
    N += (N % 2 == 0)
    M = 128*(N+1)**2+1  # 2P
    W = 8*N+1
    K = 1024*N*M*M*W
    fixed = []
    mass = moment = 0  # baseline, units of 2p
    tick = 1

    def pulse(literal, orientation):
        nonlocal tick, mass, moment
        home = tick if orientation == 1 else tick+1
        fixed.append((home, K//M, literal, orientation))
        mass -= M
        moment -= M*home
        tick += 2

    def probe(w, extra4):
        nonlocal mass, moment
        t4 = 2*(mass*w-moment)+extra4
        require(-2*N*M*W <= t4 <= -1, "invalid threshold")
        fixed.append((w, 2*w+K+t4, 0, 0))
        mass -= 1
        moment -= w

    for row in clauses:
        for x in row:
            pulse(x,1)
        probe(tick,M*(2*len(row)-1))
        tick += 1
        for x in row:
            pulse(x,-1)
    require(tick-1 <= 2*N, "clause span")
    probe(8*N,16*N)
    if len(fixed) < N:
        fixed.append((W,K//M,0,1))  # fixed right pulse, not a probe
    return (N,M,W,K,tuple(fixed))


def place(board, bits):
    """Track only the input sign and its own bit at each moving circle."""
    N,M,W,K,fixed = board
    circles = []
    for home,radius,literal,orientation in fixed:
        if literal:
            value = int(bool(bits[abs(literal)-1]) == (literal > 0))
            home += orientation*value
        circles.append((home,radius,1 if orientation else -1))
    return N,M,W,K,circles


def read(settings):
    """Use integer endpoints of each geometric half-period window, not the DNF."""
    N,M,W,K,circles = settings
    mass = moment = last = 0
    lamps = []
    require(len(circles) == N and N%2 and M >= 4*N+1 and M%2, "board")
    for w, radius, side in circles:
        require(last < w <= W and radius >= 2*(W+1), "clearance")
        last = w
        s = mass*w-moment  # twice S
        length = radius-2*w
        if side > 0:
            bound = -((K-2*s)//length)
            p = bound+(bound%2 == 0)   # twice the smallest allowed half-odd integer
            require(p == -M, "input displacement")
        else:
            bound = (K+2*s)//length
            p = bound-(bound%2 == 0)
            require(abs(2*s-(length-K)) >= 1 and abs(p)==1, "threshold")
            lamps.append((p+1)//2)
        leaf = -K-2*s+p*length
        neighbor = leaf-2*side*length
        require(-2*K+1 <= leaf <= -1 and
                (neighbor <= -2*K-1 if side>0 else neighbor >= 1), "margin")
        mass += p
        moment += w*p
    terminal = -K+2*moment-mass*(K//(4*N*M))
    require(-2*K+1 <= terminal <= -1, "terminal")
    return tuple(lamps)


def main():
    rows = tuple(product((0,1),repeat=3))
    for table in range(256):
        clauses = [tuple(i if bit else -i for i,bit in enumerate(row,1))
                   for j,row in enumerate(rows) if (table>>j)&1] or [(1,-1)]
        board = compile_dnf(clauses)
        for j,bits in enumerate(rows):
            lights = read(place(board,bits))
            require(lights[-1] == ((table>>j)&1), (table,bits,lights))
            require(lights[:-1] == tuple(int(all(bool(bits[abs(x)-1]) == (x>0)
                    for x in clause)) for clause in clauses), "intermediate")
    print("PASS: 256 three-bit functions, 2048 joint settings, all clause outputs.")
    board = compile_dnf(((1,2),(3,4)))
    for a,b,c,d in product((0,1),repeat=4):
        require(read(place(board,(a,b,c,d)))==(a*b,c*d,int(a*b or c*d)), "two arms")
    print("PASS: all 16 settings of the two-arm DNF, including intermediate bits.")


if __name__ == "__main__":
    main()
