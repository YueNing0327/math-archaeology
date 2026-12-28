"""A split 8-simplex: every proper face passes the strengthened scalar tests."""
from pathlib import Path
from fractions import Fraction as Q
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from split_column import price_tables, root_interval, decimal_down, check
from face_prices import budget
from uncentered_prices import parameters


def verify():
    a, lift = Q(1, 20), Q(24)
    lam = list(map(Q, [3, 3, 8, 16, 32, 128, 512]))
    H = [[(-1)**((i & j).bit_count()) for j in range(8)] for i in range(8)]
    for i, row in enumerate(H):
        for j, col in enumerate(H):
            check(sum(x*y for x, y in zip(row, col)) == 8*(i == j), "orthogonality")
    F = 1/sum(1/x for x in lam)
    b = [F*sum(H[i][j]/x for i,x in enumerate(lam, 1)) for j in range(8)]
    T = F**2 * sum(1/x**2 for x in lam)
    check(b[0] == 1 and max(map(abs, b)) == 1 and sum(x*x for x in b) == 8*T, "Parseval")
    check(Q("1.117") < F < Q("1.118") and T < Q(".304"), "horizontal")
    check(F < Q("1.058")**2 and a*a+F > Q("1.058")**2, "base lengths")
    print("F =", F, "T =", T, "trial gap floor:", decimal_down(root_interval(a*a+F)[0]-a))

    t = lift/64
    check(F/(F+t) > Q(".86")**2, "lift chord")
    check(a*a+t*F/(F+t) > Q(".532")**2, "minimum norm")
    single = Q("1.118")/(1-Q(".14")*Q(".304"))**2
    check(single < Q("1.220") < Q(".7")**2+Q("1.4")*Q(".532"), "delete a copy")
    check(lift*Q(".204")**2 < 1, "split contribution")
    reciprocal = (7-8*Q(".304"))/(8*Q("1.058"))+Q(".204")
    check(reciprocal > Q(".743"), "delete an ordinary column")
    check(1/Q(".743")**2 < Q("1.812") < Q(".7")**2+Q("1.4")*Q("1.058"), "ordinary gap")
    check(Q("1.812") < 1/Q(".47")**2, "squared gap")
    check(Q(".7") < min(Q(".720"),Q(".83"),Q(".65")+Q(".5")*Q(".532")), "slopes")
    print("All proper faces: gap < .700; square increase < 1.812.")
    old = price_tables()[1]
    _, cap, prices = parameters()
    tests = [(Q("2.34306")**2, old), (cap, prices), budget(0), budget(1)]
    for i, (bound, weights) in enumerate(tests):
        squares = [a*a, *lam[:2], lift, *lam[2:]]
        check(len(weights) == len(squares) and min(weights)>0, "price count")
        cost = sum(x*y for x, y in zip(squares, weights))
        check(cost < Q("5.038") < bound, "axis budget")
        print("Table", i, "cost ceil x1e9:", -(-cost*10**9//1), "budget floor x1e9:", bound*10**9//1)
    check(Q(".023") < a < Q(".60659") and a*a < Q(".617")**2, "common component")


if __name__ == "__main__":
    verify()
