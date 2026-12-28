"""Rank-seven positive-curve certificate. Python 3.10+, standard library.
Exact integer determinants; the changes proposed below are data, not assumptions.
"""
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_secants import projection, adjacent, stencil, rest
from verify_sample_count import gram, T, M, ERR, decimal, root
from verify_correlation import positive_inverse, require
indices = (0, 11, 31, 53, 75, 98, 118, 128)
D = 10 ** 38
K = [[gram(i, j) * D // T for j in range(129)] for i in range(129)]
X = [[K[i][j] + K[k][j] for i, k in zip(indices, indices[1:])] for j in range(129)]
H = [[X[i][j] + X[k][j] for j in range(7)] for i, k in zip(indices, indices[1:])]


def dot(a, b):
    require(len(a) == len(b))
    return sum((x * y for x, y in zip(a, b)))


def mv(A, b):
    return [dot(a, b) for a in A]


def det(A):
    """Fraction-free determinant. Every division is checked."""
    n = len(A)
    mat = [list(row) for row in A]
    den = 1
    sgn = 1
    for i in range(n - 1):
        if not mat[i][i]:
            for k in range(i + 1, n):
                if mat[k][i]:
                    mat[k], mat[i] = (mat[i], mat[k])
                    sgn = -sgn
                    break
            else:
                return 0
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                mat[k][j], rem = divmod(mat[k][j] * mat[i][i] - mat[k][i] * mat[i][j], den)
                require(rem == 0)
        den = mat[i][i]
    return sgn * mat[-1][-1]
MASK = (1, 120, 1191, 2416, 1191, 120, 1)

@lru_cache(None)

def coeff(offset):
    """Local eight-node interpolation followed by cardinal-spline deconvolution."""
    A = [[Q((i - offset) ** k) for i in range(8)] for k in range(8)]
    v = [Q(1)]
    for k in range(1, 8):
        v.append(-sum((Q(comb(k, t)) * v[t] * sum((Q(w * p ** (k - t), 5040) for w, p in zip(MASK, range(-3, 4)))) for t in range(k))))
    B = [row + [b] for row, b in zip(A, v)]
    for i in range(8):
        for j in range(i, 8):
            if B[j][i]:
                B[i], B[j] = (B[j], B[i])
                break
        B[i] = [q / B[i][i] for q in B[i]]
        for j in range(8):
            if j != i:
                B[j] = [u - B[j][i] * v for u, v in zip(B[j], B[i])]
    return [r[-1] for r in B]


def initial():
    C = []
    for j in range(-3, 132):
        k = min(121, max(0, j - 3))
        scalars = coeff(j - k)
        C.append([dot(scalars, row) // 1 for row in zip(*X[k:k + 8])])
    return C


def direction(C, t):
    B = C[t:t + 6]
    v = [(-1) ** j * det([row[:j] + row[j + 1:] for row in B]) for j in range(7)]
    Hv = mv(H, v)
    import math
    s = math.isqrt(dot(v, Hv) * D)
    return [x * D // s for x in Hv]

SHIFTS=[0]*70+[
    -259912900462, -1537608019177, -4473160266141, -9157776660834,
    -14888496957204, -20106460746311, -22513388425988, -19357975396562,
    -7881179673276, 14093081070014, 47437495832097, 90888761469654,
    141685724777924, 196147467440820, 250168720709710, 299633085237458,
    340745896323501, 370289827581057, 385807453609844, 385715983684829,
    369360224904258, 337010527904487, 289813006435271, 229699701147332,
    159266577313597, 81627307454218, 250696715797, -81210632641934,
    -159093062900792, -229889585068448, -290406089834862, -337900979115011,
    -370203546297321, -385807453609820, -383936561137796, -364581312802876,
    -328504838331627, -277218865176767, -212930429334627, -138461208961696,
    -57142061243236, 27313995102206, 110956555550307, 189756132574605,
    259771445295002, 317320976338812, 359154026696964, 382616576190213,
    385807453609888, 367720626734620, 328369825534777, 268892196929773,
    191628239630468, 100175864850121, -582945614781, -104483776801504,
    -204109978703742, -290851087240832, -354988566590469, -385807453609975,
    -371732094903233, -300483531818840, -159256378401060, 65087032704168,
    385807453609841,
]

def positive_frame():
    C=initial()
    v=direction(C,97)
    require(len(C)==len(SHIFTS)==135)
    A=[[x+s*y//10**20 for x,y in zip(row,v)] for row,s in zip(C,SHIFTS)]
    total=0
    for a in range(7):
        b=7-a
        for i in range(a,len(C)-b+1):
            require(det(A[:a]+A[i:i+b])>0)
            total+=1
    print('Positive edge minors checked:',total)
    return A


def basis(k,j):
    # On cell n, control n-3+j multiplies N_7(t+7-j).
    offset=7-j
    return sum((-1)**i*comb(8,i)*(offset-i)**(7-k)*(offset+1-i)**k
               for i in range(offset+1))


def discrepancy(A):
    # True basis Gram is bounded below by H/D minus 56/D times identity.
    require(D*ERR<T and M==128)
    inv=positive_inverse([[Q(x-56*int(i==j),D)
                           for j,x in enumerate(row)] for i,row in enumerate(H)])
    gram_err=root(Q(16,D**2)*sum(abs(x) for row in inv for x in row))
    worst=Q(0)
    for n in range(128):
        p,rows=stencil(n,129)
        for k in range(8):
            u=[basis(k,j) for j in range(8)]
            require(min(u)>=0 and sum(u)==5040)
            r=[sum(comb(3,i)*comb(4,k-i)*rows[i][j]
                   for i in range(max(0,k-4),min(3,k)+1))
               for j in range(4)]
            den=comb(7,k)*18
            xi=[Q(dot(r,col),den*D)-Q(dot(u,vals),5040*D)
                for col,vals in zip(zip(*X[p:p+4]),zip(*A[n:n+8]))]
            v=root(dot(xi,mv(inv,xi)))+gram_err*sum(map(abs,r))/den
            worst=max(worst,v)
    return worst+rest


def main():
    A=positive_frame()
    eta=discrepancy(A)
    d=projection(indices,adjacent(8),0,128)
    bound=eta+root(d*d+eta*eta)
    print('Uniform projection error <=',decimal(d,True))
    print('Spline shift <=',decimal(eta,True))
    require(bound<=Q(1278,10**6))
    print('Loss for at most seven signed runs <=',decimal(bound,True))


if __name__=='__main__':
    main()
