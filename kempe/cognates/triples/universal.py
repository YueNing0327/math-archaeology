"""Assembly-independent bounds on weighted RMS response of the nine-arm model.

All proof checks use integers. Decimal merely proposes a rank-k factorization.
Run: python -B kempe/cognates/triples/universal.py
"""
from decimal import Decimal, localcontext
from itertools import combinations, product
from math import comb, isqrt, lcm

ARMS = tuple(product((1, 9, 25), (81, 121, 169)))  # squared stroke limits
PAIRS = tuple(combinations(range(len(ARMS)), 2))
CENTER = [(53-a)*(b-53) for a,b in ARMS]
SCALE = 10**30
BASIS_SCALE = 10**22

# For k = 1..11, use k+1 snapshots (1e8*x, weight) to propose a space.
# No claimed optimization property of the snapshots is used in the proof.
SNAPSHOTS = [
    [(4669504709, 4293844),
     (8100000000, 5706156)],
    [(2500000000, 5137122),
     (5462994175, 2714311),
     (8100000000, 2148567)],
    [(2500000000, 1354385),
     (3806650666, 3003080),
     (7482962196, 3588610),
     (8100000000, 2053925)],
    [(2500000000, 1794523),
     (2822735289, 3223171),
     (5211687718, 2064013),
     (7719454863, 1919672),
     (8100000000, 998620)],
    [(2500000000, 560151),
     (2675842396, 1363307),
     (4311602737, 1797830),
     (6799442039, 2276505),
     (7981921283, 2637986),
     (8100000000, 1364221)],
    [(2500000000, 1200256),
     (2562342529, 2376115),
     (3260162444, 2027033),
     (5093885823, 1498011),
     (7102862209, 1223388),
     (8010234286, 1126397),
     (8100000000, 548799)],
    [(2500000000, 422220),
     (2535256952, 886236),
     (2992215700, 1018431),
     (4422727747, 1229780),
     (6352230185, 1509800),
     (7645883128, 1814181),
     (8066200208, 2049233),
     (8100000000, 1070120)],
    [(2500000000, 965234),
     (2516160508, 1841775),
     (2734222351, 1598709),
     (3520862706, 1279157),
     (5026450571, 1022527),
     (6689939619, 913733),
     (7739720193, 918390),
     (8073575453, 965108),
     (8100000000, 495368)],
    [(2500000000, 256257),
     (2512625169, 530923),
     (2685804849, 600213),
     (3325367641, 742538),
     (4599868260, 948949),
     (6143907571, 1188219),
     (7332224819, 1426043),
     (7923855687, 1627944),
     (8087898467, 1768521),
     (8100000000, 910392)],
    [(2500000000, 748208),
     (2506412967, 1484334),
     (2595810790, 1434344),
     (2941863646, 1314928),
     (3736555440, 1121601),
     (5001969196, 915815),
     (6390590148, 764277),
     (7428859944, 676024),
     (7945528340, 630085),
     (8089369761, 608900),
     (8100000000, 301483)],
    [(2500000000, 134256),
     (2505889483, 289792),
     (2586453320, 355986),
     (2891012976, 472481),
     (3578066301, 638668),
     (4679858941, 836173),
     (5957854969, 1036079),
     (7038637301, 1212339),
     (7714783832, 1347398),
     (8016169702, 1437315),
     (8094441002, 1487613),
     (8100000000, 751899)],
]


def dot(a, b):
    return sum(x*y for x,y in zip(a, b, strict=True))


def inverse(matrix):
    """Only a guide for making the candidate, not part of the proof."""
    n = len(matrix)
    data = [row + [Decimal(i == j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        pivot = data[j][j]
        data[j] = [x/pivot for x in data[j]]
        for i in range(n):
            if i != j:
                f = data[i][j]
                data[i] = [x-f*y for x,y in zip(data[i], data[j])]
    return [row[n:] for row in data]


def proposal(k):
    """Weighted SVD guide: remove one left mode, then round the remaining basis."""
    data = SNAPSHOTS[k-1]
    with localcontext() as ctx:
        ctx.prec = 68
        rows = []
        for mark, weight in data:
            x = Decimal(mark)/10**8
            values = [(x-a)*(b-x)/c for (a,b),c in zip(ARMS, CENTER)]
            rows.append([(weight*values[i]*values[j]).sqrt() for i,j in PAIRS])
        gi = inverse([[dot(row, other) for other in rows] for row in rows])
        v = [Decimal((-1)**i) for i in range(k+1)]
        for _ in range(90):
            y = [dot(row,v) for row in gi]
            size = max(map(abs,y))
            v = [x/size for x in y]
        pivot = max(range(k+1), key=lambda i: abs(v[i]))
        basis = []
        for i,row in enumerate(rows):
            if i == pivot:
                continue
            w = [v[pivot]*x-v[i]*y for x,y in zip(row,rows[pivot])]
            for b in basis:
                a = dot(w,b)
                w = [x-a*y for x,y in zip(w,b)]
            norm = dot(w,w).sqrt()
            basis.append([x/norm for x in w])
        return [[round(BASIS_SCALE*x) for x in row] for row in basis]


def mul(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return result


def root_surrogate(P, den, degree):
    """Return integer B and error bound for SCALE*sqrt(P/den) on [-1,1]."""
    target = [v*SCALE**2 for v in P] + [0]*(2*degree+1-len(P))
    B = [isqrt(target[0]//den)]
    for i in range(1,degree+1):
        rest = sum(B[j]*B[i-j] for j in range(1,i))
        B.append((target[i]-den*rest)//(2*den*B[0]))
    # Verify by squaring. This check does not depend on how B was obtained.
    lower = B[0]-sum(map(abs, B[1:]))
    assert lower > 0
    residual = sum(abs(x-den*y) for x,y in zip(target,mul(B,B),strict=True))
    d = den*lower
    return B, (residual+d-1)//d


def local_model(M, endpoint, n, degree):
    """Use x=endpoint +/- 28*((2n+1+t)/(2M))^2 on one cell, |t|<=1."""
    D = (2*M)**2
    y = [2*n+1, 1]
    x = [v*(28 if endpoint == 25 else -28) for v in mul(y,y)]
    x[0] += endpoint*D
    g = {}
    for a,b in ARMS:
        g[a] = [x[0]-D*a,x[1],x[2]]
        g[b] = [D*b-x[0],-x[1],-x[2]]
    assert g[endpoint] == [28*v for v in mul(y,y)]
    matrix = []
    squared_error = 0
    for i,j in PAIRS:
        factor, P = [1],[1]
        for z in ARMS[i]+ARMS[j]:
            if z == endpoint:
                factor = mul(factor, y)
                P = mul(P, [28])
            else:
                P = mul(P, g[z])
        B, error = root_surrogate(P, D**4*CENTER[i]*CENTER[j], degree)
        entries = mul(factor, B)
        matrix.append(entries+[0]*(degree+3-len(entries)))
        squared_error += (error*sum(map(abs,factor)))**2
    return list(zip(*matrix)), isqrt(squared_error)+1


def bernstein_table(degree):
    """Integer transform: monomials on [-1,1] to scaled Bernstein coefficients."""
    scale = lcm(*(comb(degree,l) for l in range(degree+1)))
    rows = []
    for i in range(degree+1):
        rows.append([
            (scale//comb(degree,l)) *
            sum((-1)**(l-j)*comb(i,j)*comb(degree-i,l-j)
                for j in range(max(0,l-degree+i), min(l,i)+1))
            for l in range(degree+1)])
    return rows, scale


def certify_cell(model, basis, transform, hi, denom):
    rows, error = model
    assert all(len(v)==36 for v in basis)
    residual = []
    bt = list(zip(*basis))
    for row in rows:
        c = [dot(row, v) for v in basis]
        residual.append([BASIS_SCALE**2*x-dot(c,b) for x,b in zip(row,bt,strict=True)])
    norm2 = [0]*(2*len(rows)-1)
    for i,x in enumerate(residual):
        norm2[i+i] += dot(x,x)
        for j in range(i):
            norm2[i+j] += 2*dot(x,residual[j])
    matrix, scale = transform
    values = [dot(row,norm2)*denom**2 for row in matrix]
    margin = SCALE*hi-error*denom
    assert margin > 0
    certify_below(values, scale*(BASIS_SCALE**2*margin)**2)

# Endpoints in the form (lower numerator, upper numerator, denominator).
BRACKETS = [
    (220173, 220175, 10**5),
    (114086, 114087, 10**5),
    (260182, 260183, 10**6),
    (850805, 850807, 10**7),
    (838825, 838827, 10**8),
    (285465, 285467, 10**8),
    (152086, 152087, 10**9),
    (511238, 511240, 10**10),
    (815999, 816001, 10**11),
    (313685, 313687, 10**11),
    (211986, 211987, 10**13),
]


def certify_below(values, goal, depth=14):
    """Bernstein subdivision at 1/2; all values and goal use one common denominator."""
    if max(values) < goal:
        return
    if not depth:
        raise ArithmeticError("Unverified bound")
    level = values
    n = len(values)-1
    left, right = [], []
    for j in range(n+1):
        left.append(level[0] << (n-j))
        right.append(level[-1] << (n-j))
        level = [u+v for u,v in zip(level,level[1:])]
    certify_below(left, goal << n, depth-1)
    certify_below(right[::-1], goal << n, depth-1)


def pd_integer(matrix):
    """Sylvester's criterion with exact fraction-free elimination."""
    n = len(matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    prev = 1
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1,n):
            for k in range(i+1,n):
                num = pivot*matrix[j][k]-matrix[j][i]*matrix[i][k]
                matrix[j][k], rem = divmod(num, prev)
                assert rem == 0
        prev = pivot


def certify_width_lower(k, lo, denom):
    """The smallest nonzero singular value of the probe matrix exceeds lo/denom."""
    D = 10**8
    points = SNAPSHOTS[k-1]
    assert len(points) == k+1
    W = sum(w for _,w in points)
    rows = []
    for z,w in points:
        assert 25*D <= z <= 81*D and w > 0
        vals = [(z-a*D)*(b*D-z) for a,b in ARMS]
        rows.append([isqrt((w*vals[i]*vals[j]*SCALE**2)//
                           (W*CENTER[i]*CENTER[j]*D**4)) for i,j in PAIRS])
    radius = isqrt(36*(k+1))+1
    threshold = SCALE*lo+radius*denom
    matrix = [[denom**2*dot(a,b)-int(i==j)*threshold**2
               for j,b in enumerate(rows)] for i,a in enumerate(rows)]
    pd_integer(matrix)


def verify(M=32, degree=16):
    transform = bernstein_table(2*(degree+2))
    models = [local_model(M,endpoint,n,degree)
              for endpoint in (25,81) for n in range(M)]
    for k,(lo,hi,denom) in enumerate(BRACKETS,1):
        certify_width_lower(k,lo,denom)
        basis=proposal(k)
        assert len(basis) == k
        for model in models:
            certify_cell(model,basis,transform,hi,denom)
        print("k",k,"lower",lo/denom,"upper",hi/denom)


# (number of settings, width index, strict RMS upper bound as a fraction)
CLAIMS = [(3,11,211987,10**13), (4,8,362,10**7), (5,6,143,10**5),
          (6,5,420,10**5), (7,4,348,10**4), (8,4,602,10**4),
          (9,3,984,10**4), (10,3,131,1000), (11,3,261,1000),
          (14,2,466,1000), (22,1,636,1000), (29,1,985,1000)]


def check_consequences():
    for t,k,p,q in CLAIMS:
        _,hi,den = BRACKETS[k-1]
        d = 34-t*k
        assert d>0 and (hi*q)**2 <= d*(p*den)**2
        print(f"T={t:2}, k={k:2}, blind directions>={d:2}, gamma < {p/q:.8g}")
    assert 636**2*37 < 16*1000**2
    assert all(100000*(hi-lo)<lo for lo,hi,_ in BRACKETS)
    assert 31_000_000**2*211987**2*37 < 16*10**26


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not disable proof assertions")
    verify()
    check_consequences()
