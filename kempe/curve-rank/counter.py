"""Binary carry certificates for counter.md, Python 3.11+ standard library.

Run without -O. Columns are computed at h=1/H after exact integer scaling,
and lengths are rounded outwards by isqrt. Small graphs are also enumerated.
"""
from fractions import Fraction
from math import isqrt

if __package__:
    from . import cluster, relay
else:
    import cluster, relay


SCALE = 10**12


def scaled_unit_columns(p, H):
    """Return H^(2m) times the unit, not yet binary-weighted, columns."""
    m, n = 2*p+2, 2*p+4
    size = H**(2*m)
    indices = [-j for j in range(1, p+1)] + list(range(1, p+1))

    def tensor(a, b):
        # Coefficients of -(X-Y)^2 a(X)b(Y), X=H*t, Y=H*u.
        matrix = [0]*(n*n)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                if x and y:
                    value = x*y*H**(i+j+2)
                    pos = i*n+j
                    matrix[pos+2*n] -= value
                    matrix[pos+n+1] += 2*value
                    matrix[pos+2] -= value
        return matrix

    unit = []
    for at in range(2*p):
        q = cluster.times(cluster.polynomial(indices[:at]+indices[at+1:]), [1, 0, 1])
        unit.append(tensor(q, q))
    e0 = cluster.polynomial(indices)
    # The conjugate pair contributes the average of the two complex tensors.
    carrier = [x-y for x, y in zip(tensor([0]+e0, [0]+e0), tensor(e0, e0))]
    unit.append(carrier)
    if p <= 4:
        # Check against the factor-level interpolation, without integer scaling.
        _, exact = relay.relay_columns(2*p, Fraction(1, H))
        assert all([size*x for x in column] == y for column, y in zip(exact, unit))
    return size, unit


def square(x):
    return sum(a*a for a in x)


def carry_costs(p, H, size, unit):
    """Squared edge costs, one entry per carry type, in scaled integer units."""
    m, n = 2*p+2, 2*p+4
    M = 1+sum(j*j for j in range(1, p+1))
    top = [0]*(n*n)
    top[m*n+m] = 2*size
    top[(m-1)*n+m+1] = top[(m+1)*n+m-1] = -size
    second = [0]*(n*n)
    second[(m-1)*n+m] = second[m*n+m-1] = size//H
    second[(m-2)*n+m+1] = second[(m+1)*n+m-2] = -size//H
    assert square(top) == 6*size**2 and square(second) == 4*(size//H)**2
    next_layer = [k for k, y in enumerate(second) if y]
    for column, alpha in zip(unit, list(range(-1, -p-1, -1))+list(range(1, p+1))+[0]):
        residual = [x-y-alpha*z for x, y, z in zip(column, top, second)]
        assert all(v == 0 for i, v in enumerate(residual) if i//n+i%n >= 2*m-1)
        assert sum(map(abs, residual))*H**2 <= 16*M*size
    costs = []
    for side in (0, 1):
        paid = []
        prior = [0]*(n*n)
        for j in range(1, p+1):
            term = [(1 << (j-1))*v for v in unit[p*side+j-1]]
            dep = [2*(x-y-z) for x, y, z in zip(term, prior, unit[-1])]
            prior = [x+y for x, y in zip(term, prior)]
            weight = (1 << j)-1
            assert all(dep[k] == 2*(2*side-1)*weight*second[k] for k in next_layer)
            linear = 4*weight*(size//H)
            length2 = square(dep)
            assert linear**2 <= length2
            assert length2*H**2 <= linear**2 * (H**2+(16*M)**2)
            paid.append(length2)
        costs.append(paid)
    assert costs[0] == costs[1]
    return costs[0]


def check_small_graph(p, size, unit, costs):
    """Build all legal edges and check the central layer and the budget bound."""
    S = (1 << p)-1
    carrier = unit[-1]
    left = []
    right = []
    for side, states in enumerate((left, right)):
        for k in range(S+1):
            selected = [j for j in range(p) if (k >> j) & 1]
            states.append([sum((2 << j)*unit[side*p+j][i] for j in selected)
                           for i in range(len(carrier))])
    central = set()
    edges = set()
    count = 0
    for x in range(S+1):
        for y in range(S+1):
            for c in (0, 1):
                u = (x, y, c)
                if sum(u) == S+1:
                    central.add(u)
                for a in range(S+1):
                    for b in range(S+1):
                        if a != x and b != y:
                            continue
                        for k in (0, 1):
                            v = (a, b, k)
                            if u >= v:
                                continue
                            count += 1
                            diff = [A-X+B-Y+2*(k-c)*C for A, X, B, Y, C
                                    in zip(left[a], left[x], right[b], right[y], carrier)]
                            cost = square(diff)
                            assert cost >= 24*size**2*(sum(u)-sum(v))**2
                            if sum(u) == sum(v) == S+1:
                                edges.add((u, v))
                                level = max(x, a) if x != a else max(y, b)
                                index = (level & -level).bit_length()-1
                                assert cost == costs[index]
    path = [(0, S, 1)]
    for step in range(S):
        path.extend([(step+1, S-step, 0), (step+1, S-step-1, 1)])
    assert central == set(path)
    assert edges == {tuple(sorted([u, v])) for u, v in zip(path, path[1:])}
    assert count == (1 << (2*p))*(4*S+1)
    print(f"  {2*(S+1)**2} vertices, {count} edges; central layer is a {2*S}-edge chain.")


def decimal(x):
    return f"{x//SCALE}.{x%SCALE:012d}"


def certificate(p, H):
    S = (1 << p)-1
    A = (p-1)*(1 << p)+1
    M = 1+sum(j*j for j in range(1, p+1))
    assert H >= 8*A and p <= A and M <= 2*A
    size, unit = scaled_unit_columns(p, H)
    costs = carry_costs(p, H, size, unit)
    lo, hi = 0, 0
    for j, squared in enumerate(costs, 1):
        times = 2 << (p-j)
        floor = isqrt(squared*(SCALE*times)**2)//size
        lo += floor
        hi += floor+1
    assert (8*A)**2*(H**2+(16*M)**2) <= 17*H**4
    assert hi**2 < 96*SCALE**2
    ratio = f", shorter-step ratio > {isqrt(96*SCALE**2)//hi}" if p > 1 else ""
    print(f"p={p}, degree={4*p+6}, h=1/{H}, {2*S} windows, "
          f"D in [{decimal(lo)}, {decimal(hi)}){ratio}")
    if p <= 4:
        check_small_graph(p, size, unit, costs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for bits in (1, 2, 3, 4, 5, 8, 10, 20, 30):
        certificate(bits, max(1000, 8*((bits-1)*2**bits+1)))
