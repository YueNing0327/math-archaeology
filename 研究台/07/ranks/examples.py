"""Two small integer witnesses and the field-independent graph counts in section 5."""
from collections import Counter
from itertools import combinations
import json


def check(condition):
    if not condition:
        raise ValueError("Witness mismatch")


def product(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def witness(G, T, expected):
    # G has three columns. Checking a unit minor makes the rank valid over every field.
    Z = product(product(G, zip(*T)), zip(*G))
    check(all(x in (-1, 0, 1) for row in Z for x in row))
    minor = next(I for I in combinations(range(len(Z)), 3)
                 if abs(det3([[Z[i][j] for j in I] for i in I])) == 1)
    weights = [sum(x != 0 for x in row) for row in Z]
    check(sum(weights) == expected)
    return dict(rank=3, weight=sum(weights), rows=weights, unit_principal_minor=minor)


def graph_counts():
    # Core terminals 0,1; intermediate vertices 2,3,4. In cube i identify binary
    # vertices 000,001 with 0,i+2 respectively. Only the glued edge is duplicated.
    edges = {tuple(sorted((v, w))) for w in (2, 3, 4) for v in (0, 1)}
    for i in range(3):
        labels = [0, i+2] + list(range(5+6*i, 11+6*i))
        for u in range(8):
            for bit in (1, 2, 4):
                edges.add(tuple(sorted((labels[u], labels[u ^ bit]))))
    edges = sorted(edges)
    check(len(edges) == 39 and {v for edge in edges for v in edge} == set(range(23)))
    masks = [(1 << u) | (1 << v) for u, v in edges]

    def induced(vertices):
        mask = sum(1 << v for v in vertices)
        return [i for i, edge in enumerate(masks) if edge & mask == edge]

    counts, shapes = Counter(), Counter()
    for n in range(4, 8):
        for vertices in combinations(range(23), n):
            candidates = induced(vertices)
            for dim, bound in [(1, 4), (2, 6), (3, 9)]:
                size = n + dim - 1
                if size > bound:
                    continue
                for S in combinations(candidates, size):
                    degree = Counter(v for i in S for v in edges[i])
                    if len(degree) != n or min(degree.values()) < 2:
                        continue
                    # Two disjoint bipartite components of minimum degree 2
                    # would need at least eight vertices. Hence dimension = e-n+1.
                    counts[dim, size] += 1
                    if dim == 3:
                        faces = sum(len(set(ang) & set(S)) == 4
                                    for ang in map(induced, combinations(vertices, 4)))
                        shapes[faces] += 1
    check(counts == {(1, 4): 21, (2, 6): 1, (3, 9): 30})
    check(shapes == {3: 24, 4: 6})
    return dict(vertices=23, edges=39, squares=counts[1, 4], six_edge_cores=counts[2, 6],
                nine_edge_supports=counts[3, 9], three_square_type=shapes[3],
                four_square_type=shapes[4])


if __name__ == "__main__":
    # Delete column 11 of G tensor G: its diagonal coefficient is zero.
    points = [(1, 0), (0, 1), (1, 1)]
    triangle = [(a*d, b*c, b*d) for a, b in points for c, d in points]
    shared = [(1, 0, 0)]*2 + [(0, 1, 0)]*2 + [(1, 1, 0)] + [(0, 0, 1)]*3 + [(1, 1, 1)]
    print(json.dumps({
        "triangle": witness(triangle, [(-1, 0, 0), (0, -1, 0), (0, 0, 1)], 34),
        "shared_edge": witness(shared, [(0, -1, 0), (-1, 1, 0), (0, 0, 1)], 38),
        "graph": graph_counts()
    }, indent=2))
