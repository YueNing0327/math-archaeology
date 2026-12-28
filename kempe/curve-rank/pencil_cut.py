"""Exact two-equation pencil and support checks for nonsplit-example.md.

    python -B kempe/curve-rank/pencil_cut.py
    python -B kempe/curve-rank/pencil_cut.py --show

Rows in the certificate are ordered as the equations of nonsplit.py.
Point indices in the output start at 1. All tests use integer arithmetic.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import comb, gcd

if __package__:
    from .isolated import annihilator, linear_combination, unflatten
    from .nonsplit import dot, monomials, outer, rank, six, ten, test_projective
else:
    from isolated import annihilator, linear_combination, unflatten
    from nonsplit import dot, monomials, outer, rank, six, ten, test_projective


def primitive(v):
    divisor = gcd(*v)
    if next(a for a in v if a) < 0:
        divisor = -divisor
    return tuple(a//divisor for a in v)


def hyperplanes(vectors):
    """Distinct hyperplanes spanned by projected points, with bases and indices."""
    width = len(vectors[0])
    result = {}
    for group in combinations(vectors, width-1):
        normals = annihilator(group, width)
        if len(normals) != 1:
            continue
        ell = primitive(normals[0])
        if ell not in result:
            hits = {i for i, x in enumerate(vectors) if dot(ell, x) == 0}
            result[ell] = group, hits
    return result


def pencil(x_basis, y_basis, equations):
    """Coefficients in S of the kernel of restriction to ker(ell) x ker(k)."""
    tensors = (outer(x, y) for x, y in product(x_basis, y_basis))
    restrictions = [tuple(dot(F, M) for F in equations) for M in tensors]
    coeffs = [primitive(a) for a in annihilator(restrictions, len(equations))]
    assert len(coeffs)+rank(restrictions) == len(equations)
    return coeffs


def decompose(ell, k, coordinates, equations):
    """Recover A and B with B[i]=0; scale the equation to avoid denominators."""
    M = linear_combination(coordinates, equations)
    i = next(i for i, a in enumerate(ell) if a)
    j = next(j for j, b in enumerate(k) if b)
    rows = unflatten(M, len(k))
    A = tuple(k[j]*a for a in rows[i])
    B = tuple(ell[i]*row[j]-ell[h]*rows[i][j] for h, row in enumerate(rows))
    scaled = tuple(ell[i]*k[j]*c for c in coordinates)
    scale = gcd(*scaled, *A, *B)
    coefficients, A, B = (tuple(t//scale for t in v) for v in (scaled, A, B))
    F = linear_combination(coefficients, equations)
    assert F == tuple(a+b for a, b in zip(outer(ell, A), outer(B, k)))
    assert rank([k, A]) == rank([ell, B]) == 2  # no rank-one equations
    return coefficients, A, B, F


def cut(a, b):
    """Return the bilinear coefficient matrix A_1 B_2 - A_2 B_1."""
    A1, B1 = a
    A2, B2 = b
    return tuple(x-y for x, y in zip(outer(B2, A1), outer(B1, A2)))


def certificate(ell, k, coeffs, equations, matrices, points, weights, hits):
    assert len(coeffs) == 2
    factors = [decompose(ell, k, row, equations) for row in coeffs]
    (v1, A1, B1, F1), (v2, A2, B2, F2) = factors
    assert rank([v1, v2]) == rank([F1, F2]) == 2
    J = cut((A1, B1), (A2, B2))
    # Changing gauge (A_i,B_i) -> (A_i+h_i*k,B_i-h_i*ell)
    # changes J only by h_1*F_2 - h_2*F_1.
    def change(A, B, h):
        return tuple(u+h*v for u, v in zip(A, k)), tuple(u-h*v for u, v in zip(B, ell))

    alternate = cut(change(A1, B1, 2), change(A2, B2, -3))
    assert alternate == tuple(z+2*y+3*x for z, x, y in zip(J, F1, F2))
    values = [dot(J, M) for M in matrices]
    assert {i for i, v in enumerate(values) if v} == hits
    assert rank([*equations, J]) == len(equations)+1
    assert rank([points[i][0] for i in hits]) == len(ell)-1
    assert rank([points[i][1] for i in hits]) == len(k)-1
    # Tests complementary to bidegree (1,1) are (m-2,0) for n=2.
    for column in zip(*(monomials(x, len(k)-3) for x, _ in points)):
        assert sum(a*b*c for a, b, c in zip(weights, values, column)) == 0
    return factors, J, primitive(values)


def exact_supports(points, matrices, R):
    """Direct complementary-row test, independent of restriction or pencil basis."""
    total_rank = rank(matrices)
    found = set()
    for chosen in combinations(range(len(points)), R):
        outside = [M for i, M in enumerate(matrices) if i not in chosen]
        drop = total_rank-rank(outside)
        # For these fixtures all strict subsets of a size-R support are excluded.
        assert drop in (0, 1)
        if drop:
            for i in chosen:
                assert rank([*outside, matrices[i]]) == total_rank
            found.add(chosen)
        # Independently check that two hyperplanes spanned by these
        # projections are available precisely on the successful tuples.
        both = all(rank([points[i][axis] for i in chosen]) == len(points[0][axis])-1
                   for axis in (0, 1))
        assert both == bool(drop)
    return found


def run_case(name, fixture, expected_count, show):
    points, equations, weights = fixture
    matrices = test_projective(points, equations)
    xs, ys = map(list, zip(*points))
    n, m = len(xs[0])-1, len(ys[0])-1
    R = comb(n+m-2, n-1)
    candidates = exact_supports(points, matrices, R)
    left, right = hyperplanes(xs), hyperplanes(ys)
    dims, found = Counter(), set()
    for ell, (x_basis, x_hits) in left.items():
        for k, (y_basis, y_hits) in right.items():
            eqs = pencil(x_basis, y_basis, equations)
            dims[len(eqs)] += 1
            hits = x_hits & y_hits
            assert len(eqs) <= 2 and len(hits) <= R
            assert (len(eqs) == 2) == (len(hits) == R)
            if len(eqs) != 2:
                continue
            factors, J, readings = certificate(
                ell, k, eqs, equations, matrices, points, weights, hits)
            key = tuple(sorted(hits))
            assert key not in found
            found.add(key)
            if show:
                print(f"  points {tuple(i+1 for i in key)}, ell={ell}, k={k}")
                for v, A, B, _ in factors:
                    print(f"    coefficients {v}, A={A}, B={B}")
                print(f"    J={unflatten(J, len(k))}, normalized readings={readings}")
    assert found == candidates and len(found) == expected_count
    assert sum(dims.values()) == len(left)*len(right)
    print(f"{name}: R={R}, {comb(len(points), R)} supports checked, "
          f"{len(left)} x {len(right)} hyperplane pairs; "
          f"kernel dimensions 0/1/2: {dims[0]}/{dims[1]}/{dims[2]}.")
    return len(found)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="print every pencil certificate")
    args = parser.parse_args()
    count = run_case("Six", six(), 15, args.show)
    count += run_case("Ten (1,...,9)", ten(list(range(1, 10))), 0, args.show)
    count += run_case("Ten (-3,1,...,8)", ten([-3]+list(range(1, 9))), 1, args.show)
    print(f"PASS: {count} pencils, exact support agreement, gauges and weighted identities.")


if __name__ == "__main__":
    main()
