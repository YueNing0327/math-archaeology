"""Two finite tables from ring-gap-align.md. Standard library.
Each pair C|D means B_k(C,D) with first length N and second k-N.
A core is (outer indices, (bottom left, bottom right)).
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb

from verify_ring_gap_slots import dimension


def partitions(n, floor=1):
    if not n:
        yield ()
    for a in range(floor, n+1):
        for tail in partitions(n-a, a):
            yield (a,)+tail


def cores(n):
    for i in range(n):
        for j in range(i+1, n-i+1):
            for outer in partitions(n-i-j):
                yield outer, (i, j)


@cache
def shape(core):
    """Interpolate the one-edge shape at center 1 over Q."""
    outer, (i, j) = core
    degree = 2*(sum(outer)+i+j-1)
    result = [Fraction(0)]*(degree+1)
    basis = [1]
    for u in range(3, 4+degree):
        L, V = (1-u)**2, u*u
        def edge(a, b):
            return L**a*(1-V**b)+V**a*(L**b-1)+V**b-L**b
        val = Fraction(edge(i+1, j+1), edge(1, 2))
        for m in outer:
            val *= (V**(m+1)-1)//(V-1)
        gap = val-sum(a*u**r for r, a in enumerate(result))
        correction = gap/sum(a*u**r for r, a in enumerate(basis))
        for r, a in enumerate(basis):
            result[r] += a*correction
        basis = [a-u*b for a, b in zip([0]+basis, basis+[0])]
    return tuple((j, c) for j, c in enumerate(result) if c)


def add(target, source, scalar):
    for label, value in source.items():
        updated = target.get(label, 0)+scalar*value
        if updated:
            target[label] = updated
        else:
            target.pop(label, None)


def columns(n, sign):
    for a in range(1, n//2+1):
        for left in cores(a):
            for right in cores(n-a):
                if 2*a == n and (left > right or (left == right and sign < 0)):
                    continue
                row = {(left, right): Fraction(1)}
                if left != right:
                    row[right, left] = Fraction(sign)
                image = Counter()
                for (c, d), coeff in row.items():
                    for i, x in shape(c):
                        for j, y in shape(d):
                            image[i, j] += x*y*coeff
                yield row, {k: x for k, x in image.items() if x}


def table(n, sign):
    pivots = {}
    blind = []
    for row, image in columns(n, sign):
        while image:
            p = min(image)
            if p not in pivots:
                scale = image[p]
                pivots[p] = ({k: x/scale for k, x in row.items()},
                             {k: x/scale for k, x in image.items()})
                break
            r, v = pivots[p]
            scalar = -image[p]
            add(row, r, scalar)
            add(image, v, scalar)
        else:
            blind.append(row)
    for row in blind:
        result = Counter()
        for (c, d), coeff in row.items():
            if row.get((d, c), 0) != sign*coeff:
                raise ArithmeticError("exchange sign")
            for i, x in shape(c):
                for j, y in shape(d):
                    result[i, j] += x*y*coeff
        if not row or any(result.values()):
            raise ArithmeticError("kernel")
    return len(pivots), blind


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offset", nargs="?", type=int, default=6)
    parser.add_argument("--rows", action="store_true", help="print actual kernel bases")
    args = parser.parse_args()
    n = args.offset
    if n < 2:
        parser.error("offset must be at least 2")
    total = 0
    for name, sign in (("odd", 1), ("even", -1)):
        rank, blind = table(n, sign)
        m = n-2
        expected_rank = int(sign == 1) if m == 0 else m*m+1+sign*int(m % 2 == 0)
        if rank != expected_rank:
            raise ArithmeticError((name, rank, expected_rank))
        total += rank
        print("offset", n, name, "columns", rank+len(blind), "rank", rank, "blind", len(blind))
        if args.rows:
            for j, row in enumerate(blind, 1):
                print(j, " ".join(f"{q}*{c}|{d}" for (c, d), q in row.items()))
    expected = dimension(2, n-2)
    if total != expected:
        raise ArithmeticError((total, expected))
    print("PASS: joint rank", total, "of", comb(n+1, 3), "ordered shapes")


if __name__ == "__main__":
    main()
