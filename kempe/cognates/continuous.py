"""Upper over the whole motion, lower via an integer Gram certificate.
See continuous.md. Only the convenience printouts use floating point.
"""
from itertools import combinations
from math import isqrt

if __package__:
    from . import finite
else:
    import finite
arms = finite.ARMS
pairs=list(combinations(range(9),2))
q=[(53-a*a)*(b*b-53) for a,b in arms]
beta=[0]+[4*q[i]*q[j] for i,j in pairs]
SCALE = 10**24

def rational_row(setting, numerator, denominator, flipped=None):
    q=[(numerator-a*a*denominator)*(b*b*denominator-numerator) for a,b in arms]
    if flipped is None:
        flipped = finite.FLIPS[setting]
    signs=[-1 if i in flipped else 1 for i in range(9)]
    result=[4*numerator*denominator*SCALE]
    for i,j in pairs:
        a,b=arms[i]
        c,d=arms[j]
        initial=((a*b-c*d)*denominator)**2+q[i]+q[j]
        result.append(initial*SCALE-2*signs[i]*signs[j]*isqrt(q[i]*q[j]*SCALE*SCALE))
    return result

# A candidate, NOT a fitted answer assumed to be good. Independent of x.
# First entry for the intercept, then in itertools.combinations order.
U = (
    12129028362428730934811659917,
    -114694428395182243915261568204475,
    51417479366444065599277199145671,
    -92111986170804229963082005798219,
    5326635516794561677517799871925,
    -5185417353884738063959789420104,
    25513838230195095570256790010607,
    725976817299018041462357314244,
    -838195135707949314204815917892,
    6147441449865736419604036879197,
    153083179959494253841977269750588,
    2446550841793827942443410876806,
    6096712109800319752831204171946,
    -37183066394314653413099482414788,
    2589646003602397688567933715697,
    -1404607573390644880573641525651,
    -66174557323288599467715492271382,
    -5662340503456349274084813030981,
    -1610576967764433998634973878173,
    13966926040018149622139146424035,
    -2661231155987757030578679046227,
    1745581714500466375553954853882,
    -7024487489043630259564703067567,
    6022927034602610154784837249215,
    -7149886627738064832958627545127,
    954452684812594905046837109632,
    2280520177719581876796639998913,
    -4800624157642193529297322868142,
    1633797622574144849842518465885,
    -2624252449371171715239104077612,
    1169487903117714008429595209483,
    -712696360548302781766380860952,
    -187632383635824261323190292419,
    1802030733491738312503099252353,
    -1813562022061204266813340918282,
    -1519080034613257404461695210014,
    1216564436371655096005809710921,
)


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out


def add(a, b, k=1):
    out = a+[0]*max(0, len(b)-len(a))
    for i, v in enumerate(b):
        out[i] += k*v
    return out


def scaled_root(p, degree):
    """Enclose SCALE*sqrt(p) on [-1,1] by a polynomial plus absolute error."""
    target = [v*SCALE**2 for v in p]
    b = [isqrt(target[0])]
    for i in range(1,degree+1):
        r = target[i] if i < len(target) else 0
        r -= sum(b[j]*b[i-j] for j in range(1,i))
        b.append(r//(2*b[0]))
    # Only this residual, not the coefficient recipe, matters to validity.
    lo = b[0]-sum(map(abs,b[1:]))
    assert lo > 0
    err = sum(map(abs,add(target,mul(b,b),-1)))
    return b, (err+lo-1)//lo


def piece(M, edge, n, degree):
    d = (2*M)**2
    y = [2*n+1, 1]
    x = add([edge*d],mul(y,y),28 if edge == 25 else -28)
    base = [4*U[0]*SCALE*d*v for v in x]
    rows = {s:base for s in finite.FLIPS}
    err = 0
    factors = []
    for a,b in arms:
        factors.append([(a*a,add(x,[-a*a*d])), (b*b,add([b*b*d],x,-1))])
    squares = [mul(f[0][1],f[1][1]) for f in factors]
    for weight, (i,j) in zip(U[1:],pairs, strict=True):
        a,b = arms[i]
        c,e = arms[j]
        poly = add(add([((a*b-c*e)*d)**2],squares[i]),squares[j])
        prefactor, radicand = [1], [1]
        for z,f in factors[i]+factors[j]:
            if z == edge:
                assert f == [28*v for v in mul(y,y)]
                prefactor = mul(prefactor,y)
                radicand = mul(radicand,[28])
            else:
                radicand = mul(radicand,f)
        approx, error = scaled_root(radicand,degree)
        error *= sum(map(abs,prefactor))
        approx = mul(prefactor,approx)
        err += 2*abs(weight)*error
        for setting, flipped in finite.FLIPS.items():
            sign = -1 if (i in flipped) != (j in flipped) else 1
            r = add(rows[setting],poly,SCALE*weight)
            rows[setting] = add(r,approx,-2*weight*sign)
    return max(sum(map(abs,r)) for r in rows.values())+err


def upper(M,degree=16):
    worst = max(piece(M,z,n,degree) for z in (25,81) for n in range(M))
    norm2 = sum(a*b*b for a,b in zip(beta,U,strict=True))
    assert norm2 > 0
    return worst**2, norm2*(SCALE*(2*M)**4)**2


def check_flip():
    """Same coefficients and intercept. Upper and lower via integer arithmetic."""
    vector = rational_row(None, 53, 1, flipped=(0,))
    total = sum(a*b for a,b in zip(vector, U, strict=True))
    allowance = 2*sum(map(abs, U[1:]))
    den2 = SCALE**2 * sum(b*z*z for b,z in zip(beta, U, strict=True))
    assert total+allowance < 0
    assert (total+allowance)**2*10**12 > 830423**2 * den2
    assert (total-allowance)**2*10**12 < 830424**2 * den2
    print("Single elbow #1 at x=53: -0.830424 < normalized residual < -0.830423.")


# Candidates found numerically. The only data used for certification are
# integers (setting, numerator of squared endpoint separation, weight).
DENOMINATOR = 9663676416
SETTINGS = (
    (0, 241591910428, 8827),
    (0, 242091491328, 19439),
    (0, 248532369408, 23256),
    (0, 273323327488, 25095),
    (0, 363264409600, 39446),
    (0, 476117401600, 64492),
    (0, 782757789668, 57602),
    (0, 782371979264, 113216),
    (0, 776690794496, 109114),
    (0, 753855954944, 103026),
    (0, 698328612864, 94188),
    (0, 601256689664, 82153),
    (6, 241591910428, 1436),
    (6, 242032771072, 2883),
    (6, 248759910400, 3027),
    (6, 277301624832, 3504),
    (6, 347729231872, 4484),
    (6, 467023101952, 6344),
    (6, 782757789668, 16969),
    (6, 782371979264, 32347),
    (6, 776899985408, 27520),
    (6, 754314706944, 20840),
    (6, 698328612864, 14573),
    (6, 598940909568, 9659),
    (11, 241591910428, 3760),
    (11, 241878630400, 7448),
    (11, 245908307968, 7065),
    (11, 262797721600, 6493),
    (11, 305417617408, 6070),
    (11, 384943194112, 5957),
    (11, 497579655168, 6457),
    (11, 782757789668, 8966),
    (11, 782371979264, 17553),
    (11, 777105506304, 15807),
    (11, 755668942848, 12985),
    (11, 704508919808, 10154),
    (11, 614843088896, 7844),
)


def positive_definite(matrix):
    """Sylvester's criterion via successive leading minors (Bareiss)."""
    n = len(matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    prev = 1
    for i in range(n):
        pivot = matrix[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1,n):
            y = matrix[j][i]
            for z in range(i+1,n):
                num = pivot*matrix[j][z]-y*matrix[i][z]
                matrix[j][z], rem = divmod(num,prev)
                assert not rem
        prev = pivot
    return True


def certify_lower():
    from pathlib import Path
    import csv
    D = DENOMINATOR
    assert len(SETTINGS) == len(set((s,n) for s,n,_ in SETTINGS)) == 37
    assert all(25*D < n < 81*D and w > 0 and s in finite.FLIPS for s,n,w in SETTINGS)
    rows = [rational_row(s,n,D) for s,n,_ in SETTINGS]
    wt = [w for _,_,w in SETTINGS]
    with Path(__file__).with_name("plan37.csv").open(encoding="utf-8-sig", newline="") as file:
        recorded = list(csv.DictReader(file))
    for entry, (s,n,w) in zip(recorded, SETTINGS, strict=True):
        assert [int(entry[key]) for key in ("setting","x_numerator","x_denominator",
                "weight_numerator","weight_denominator")] == [s,n,D,w,sum(wt)]
        assert entry["down_elbows"] == (";".join(str(i+1) for i in finite.FLIPS[s]) or "none")
    cols = list(zip(*rows))
    M = [[sum(a*b*w for a,b,w in zip(x,y,wt)) * 10**26
          for x in cols] for y in cols]
    for j in range(37):
        M[j][j] -= 3181**2 * sum(wt) * (SCALE*D*D)**2 * beta[j]
    assert positive_definite(M)
    assert min(beta[1:]) >= 1 and 72*10**13 < SCALE*D*D
    print("37 weighted poses match CSV; strict lower bound 3.18e-10; all leading minors positive.")
    print("Counts:", {s:sum(z == s for z,n,w in SETTINGS) for s in finite.FLIPS},
          "weight denominator:",sum(wt))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    certify_lower()
    check_flip()
    a,b = upper(512)
    print("Continuous bound, normalized, rounded:",(a/b)**.5)
    assert a*10**24 < 327**2*b
    print("All three full strokes, any weights: strict upper bound 3.27e-10.")
