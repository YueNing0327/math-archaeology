"""Closed dyadic cover and log hints for six-normal §5 (6).
All splits and every arithmetic bound are checked in the Lean kernel.
Run python -B HexReserveCells.py --emit to regenerate the source.
Use --staging to place sources below .build/budget/JointEntropy.
"""
from pathlib import Path
import argparse
from make_cells import S, I, q, one, certify, head, count

zero, two = q(0), q(2000)
C = I(6931471805599453094 * 10**23, 6931471805599453095 * 10**23)
J = I(42853038103913 * 10**28,42853038103920 * 10**28)
join = q(4000)*J
cost = q(4000)*((one+q(535))*J-q(535))
K = (q(535)-q(290))*(q(535)-q(290))/(two*(q(350)/q(3000)-q(60)/q(4000)-q(535)+cost))
splice = one+(q(535)-q(290))/K
cap = q(104715)/q(100000)


def mx(a, b):
    return -((-a).cap(-b))


def shift(b):
    return C.cap(one/q(6000)*(one-b)/b)


def slope(r):
    return cap.cap(mx(zero,((r/q(4000)).cap((r+C)/q(5000))).exp()-one))


def loss(b, hints):
    xi = shift(b)
    t = -b.log(hints)+xi
    x, y = one.cap(t), mx(zero, splice.cap(t)-one)
    head = q(535) if t.hi <= join.lo else slope(mx(join,t))
    m = x*x*(q(350)-q(60)*x)+K*y+(head-q(535))
    w = mx(m-b, zero)
    return (one+xi)*m+w*w/two


def gain(b, hints):
    f = b.log(hints)
    t = -f+shift(b)
    x, y, z = one.cap(t), mx(zero, splice.cap(t)-one), mx(zero,t-splice)
    b0 = q(350)*(x*x*x)/q(3000)-q(60)*(x*x*x*x)/q(4000)
    gap = zero
    if t.hi > join.lo:
        r = mx(join,t)
        m = slope(r)
        g = (one+m).log(hints)
        dual = (one+m)*mx(zero,g-C)-mx(zero,m-one)
        line = m*r-q(4000)*((one+m)*g-m)-dual
        gap = line-(q(535)*r-cost)
    return b-one-f+(b0+q(290)*y+K*y*y/two+q(535)*z+gap)


def split(b, depth=0):
    h = []
    left = loss(b.low(),h)
    right = gain(b.high(),h)
    if right.lo - left.hi > S//10**6:
        return h
    if depth > 30:
        raise ArithmeticError(b)
    return ("splitZ", *(split(z,depth+1) for z in b.children()))


def emit(tree, where):
    imports = []
    parts = []
    def export(t, name, box):
        if count(t) <= 160:
            i = len(imports)
            filename = f"CellsHexReserve{i}"
            imports.append(f"import JointEntropy.{filename}")
            chunk = head().replace("IntervalCover","HexReserveMidDefs").replace(
                "make_cells.py","HexReserveCells.py").replace(
                "namespace JointEntropy.Cert","namespace JointEntropy.Hex.ReserveMid\nopen JointEntropy.Cert")
            chunk += certify(t, name, "test",box,"(q 0)")
            chunk += "end JointEntropy.Hex.ReserveMid\n"
            (where/f"{filename}.lean").write_text(chunk, encoding="utf8")
            print(filename, count(t))
            return
        export(t[1],name+"L",box+".left")
        export(t[2],name+"R",box+".right")
        parts.append(f"theorem {name} : Covered test {box} (q 0) :=\n  Covered.splitZ {name}L {name}R")
    export(tree,"certified","(bounds 50 980)")
    out = "\n".join(imports)+"\n\nnamespace JointEntropy.Hex.ReserveMid\nopen JointEntropy.Cert\n\n"
    out += "\n\n".join(parts)+"\n\nend JointEntropy.Hex.ReserveMid\n"
    (where/"CellsHexReserve.lean").write_text(out, encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit",action="store_true")
    parser.add_argument("--staging",action="store_true")
    opts = parser.parse_args()
    box = I(q(50).lo,q(980).hi)
    tree = split(box)
    print("count",count(tree))
    if opts.emit:
        root = Path(__file__).parent
        if opts.staging:
            root = root/".build"/"budget"
        emit(tree,root/"JointEntropy")

