"""Raw Airy word ranks and the Hamiltonian jet bounds. Standard library only."""
from fractions import Fraction as Q
from math import factorial, gcd
from verify_ring_edge_depth_finite import Transfer, require
from verify_ring_slope_upper import dimensions


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def coefficient(transfer, word):
    weight = 0
    vector = ()
    for k in reversed(word):
        vector = transfer.backward(0, weight, k, vector)
        weight += k
    require(weight == transfer.n, "weight")
    return Q(dot(transfer.initial(), vector), 3*16**weight)


def integer_basis(rows):
    # Row space over Q, with primitive integer pivots.
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                g = gcd(*v)
                basis[i] = tuple(y//g for y in v)
                break
            r = basis[i]
            v = [a*r[i]-x*b for a, b in zip(v, r)]
            g = gcd(*v) or 1
            v = [a//g for a in v]
    return list(basis.values())


def check_words(limit=24):
    # The independent transfer uses p=b-V/4 and V, not the b,V derivative basis.
    # Generate full prefix and suffix spans one letter at a time.
    base = Transfer(limit)
    suffix = [[], []]
    for n in range(2, limit+1):
        rows = [base.source(0, n)]
        for r in range(2, n):
            rows.extend(base.backward(0, r, n-r, v) for v in suffix[r])
        suffix.append(integer_basis(rows))
        require(len(suffix[n]) == max(1, n-2), ("suffix", n))
    cuts = 0
    for w in range(5, limit+1):
        t = Transfer(w)
        r = w-4
        lhs = coefficient(t, (1,)*r+(2, 2))
        rhs = coefficient(t, (2,)+(1,)*r+(2,))
        require(lhs == Q(5, 96)*factorial(r+2)*Q(3, 2)**(r+1) and not rhs, ("swap", w))
        prefix = [[t.initial()]]
        peak = 1
        for p in range(1, w-1):
            n = w-p
            prefix.append(integer_basis(
                base.forward(0, n, p-u, row) for u in range(p) for row in prefix[u]))
            matrix = [[dot(a, b) for b in suffix[n]] for a in prefix[p]]
            rank = len(integer_basis(matrix))
            if p >= 3 and n >= 3:
                require(rank == min(p+1, n-2), ("rank", w, p, rank))
                cuts += 1
            peak = max(peak, rank)
        if w >= 9:
            require(peak == (w-1)//2, ("peak", w))
    print("PASS: swaps through", limit, "; exact interior cuts", cuts, "; all peaks from 9.")


def check_bounds():
    # Count by the number (0, 1, or at least 2) of differentiated A factors.
    limit = 255
    p = [1]+[0]*limit
    jets = [[1]+[0]*limit, [0]*(limit+1), [0]*(limit+1)]
    for size in range(1, limit+1):
        for j in range(size, limit+1):
            p[j] += p[j-size]
            if size >= 2:
                for count in range(3):
                    new = min(2, count+int(size > 2))
                    jets[new][j] += jets[count][j-size]
    v = dimensions(limit)
    for k in range(3, limit):
        require(jets[1][k]+jets[2][k] == p[k]-p[k-1]-int(k % 2 == 0), ("jet", k))
        require(jets[1][k] == (k-1)//2, ("variation", k))
    for w in range(3, limit+1):
        ceiling = sum(p[:w:2])-p[w]+(p[w+1]-p[w] if w % 2 == 0 else 0)
        full = sum(jets[1][w-1:2:-2])+sum(jets[2][w-1:2:-2])
        restricted = sum(jets[2][w-1:2:-2])
        a = v[w]-w%2-full
        b = v[w]-w%2-ceiling-restricted
        require(full <= p[w-1] and ceiling+restricted <= w*p[w], ("asymptotic", w))
        if w >= 63:
            require(a > 0, ("geometry", w))
        if w >= 76:
            require(b > 0, ("joint", w))
        if w in (63, 76, 100):
            print("weight, dimension, geometric cap, scalar cap, restricted cap, deficits:",
                  w, v[w], full, ceiling, restricted, a, b)
        if w == 63:
            require(a == 85894, "63")
        if w == 76:
            require(b == 175522, "76")
    print("PASS: weighted jet counts and positive deficits through 255.")


if __name__ == "__main__":
    check_words()
    check_bounds()
