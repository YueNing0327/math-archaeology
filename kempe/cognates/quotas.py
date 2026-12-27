"""Integer checks for quotas.md. Counts poses, not individual distance channels."""
from math import comb

if __package__:
    from .budget import cost
else:
    from budget import cost


def bounds(m, p, s):
    """Upper bound on rank loss if s of the T optimal settings are kept."""
    ntests, dimension = cost(m, m, p)
    a, k = p+1, p+2
    d = ntests-s
    assert 1 <= s < ntests
    cap = min(m, 1 << d, k*(d+1)//a)
    quotient, remainder = divmod(m, cap)
    diagonal = a*(quotient*comb(cap, 2)+comb(remainder, 2))
    adjacent = min(d*k, m*a-k)
    if m == 3 and s == 2:
        adjacent = min(adjacent, a-1)
    loss = comb(m, 2)*(diagonal+2*adjacent)
    base = (dimension+ntests-1)//ntests
    return dimension-loss, base


def small_checks():
    count = 0
    for m in range(3, 12):
        states = []
        for p in range(m):
            t, _ = cost(m, m, p)
            for s in range(1, t):
                rank, base = bounds(m, p, s)
                states.append((rank-s*(base+1), p, s))
                count += 1
        print("side", m, "least slack (value, degree, retained):", min(states))
        assert min(states)[0] >= 0
    return count


def quota(m, p):
    t, n = cost(m, m, p)
    load = (n+t-1)//t
    certified = min(bounds(m, p, s)[0]//s for s in range(1, t))
    assert certified >= load+1
    print(f"{m}x{m}, degree {p}: settings {t}, positions {n}; "
          f"balanced max {load}; {load+1} per setting tolerates {(load+1)*t-n} losses; "
          f"certified up to {certified} per setting without loss of full spark.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use normal Python without -O")
    print("Checked triples:", small_checks())
    for m, p in [(3, 0), (4, 0), (5, 3), (8, 0), (8, 2), (12, 1)]:
        quota(m, p)
