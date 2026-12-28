"""Clocked two-gap transfer: exact formal and finite-sum tests."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache

from verify_ring_slope_upper import dimensions, require


def clock_size(w):
    return max(1, (w-1)//2)


def words(w):
    if w == 0:
        yield ()
    for k in range(2, w+1):
        for tail in words(w-k):
            yield (k,)+tail


def power(indices, q, charge=4):
    return sum((k-2-(charge if i < len(indices)-1 else 0)) << (i % q)
               for i, k in enumerate(indices))


def hoffman_code(indices):
    return 4-(2 << len(indices))+sum(1 << j for j, k in enumerate(indices) if k == 3)


def check_words():
    count = 0
    for w in range(2, 27):
        q = clock_size(w)
        d = w//2
        order = (4 << d)-1
        seen = Counter()
        targets = []
        for indices in words(w):
            count += 1
            code = power(indices, q)
            require(code == power(indices, d), "minimal clock does not wrap a nonzero digit")
            require(4-(2 << d) <= code < 4+(1 << d), "support")
            seen[code % order] += 1
            if max(indices) <= 3:
                require(hoffman_code(indices) == code, "Hoffman exponent")
                targets.append(indices)
        for target in targets:
            require(seen[hoffman_code(target) % order] == 1, (w, target))
        for small in range(1, q):
            target = [3] + [2]*(q-1)
            if not w % 2:
                target[1] = 3
            other = target[:]
            other[0] -= 1
            other[small] += 1
            require(sum(target) == sum(other) == w and other != target and
                    power(target, small) == power(other, small), "short clock collision")
    examples = [((2, 2, 3), (4, 3)), ((2, 2, 2, 3), (4, 3, 2)),
                ((2, 2, 3, 3), (6, 2, 2)), ((2, 3, 3, 3, 3), (8, 2, 2, 2))]
    for charge, (target, other) in enumerate(examples):
        require(target != other and sum(target) == sum(other) and
                power(target, 7, charge) == power(other, 7, charge), "charge collision")
    print("PASS: all", count, "words through weight 26, Fourier residues and collisions.")


@lru_cache(None)
def finite_sum(indices, n):
    if not indices:
        return Q(1)
    return sum((finite_sum(indices[:-1], j-1)/j**indices[-1]
                for j in range(1, n+1)), Q(0))


def product(q, z, n, w):
    # Row of the ordered matrix product truncated to degree w.
    # Last column is the absorbing state, initially empty.
    grid = [Q(z)**(1 << r) for r in range(q)]
    row = [[Q(0)]*(w+1) for _ in range(q+1)]
    row[0][0] = Q(1)
    for j in range(1, n+1):
        out = [v[:] for v in row]
        for r, t in enumerate(grid):
            for k in range(2, w+1):
                b = t**(k-2)/j**k
                m = b/t**4
                for h in range(w-k+1):
                    if row[r][h]:
                        out[q][k+h] += b*row[r][h]
                        out[(r+1) % q][k+h] += m*row[r][h]
        row = out
    return row[q][w]


def interpolate(values):
    # Newton interpolation at 2, 3, ..., into ascending monomial order.
    coefficients = [Q(0)]*len(values)
    basis = [Q(1)]
    for r in range(len(values)):
        for j, v in enumerate(basis):
            coefficients[j] += values[0]*v
        values = [(b-a)/(r+1) for a, b in zip(values, values[1:])]
        basis = [a-(r+2)*b for a, b in zip([Q(0)]+basis, basis+[Q(0)])]
    return coefficients


def check_product():
    n = 6
    for w in range(2, 10):
        d = w//2
        q = clock_size(w)
        low = 4-(2 << d)
        high = 4+(1 << d)
        values = [product(q, z, n, w)*Q(z)**(-low) for z in range(2, 2+high-low)]
        recovered = interpolate(values)
        expected = [Q(0)]*(high-low)
        for indices in words(w):
            value = finite_sum(indices, n)
            expected[power(indices, q)-low] += value
            if max(indices) <= 3:
                require(recovered[hoffman_code(indices)-low] == value, ("target", w, indices))
        require(expected == recovered, ("entire integral Laurent range", w))
        for small in range(1, q):
            z = Q(5, 2)
            direct = sum(finite_sum(indices, n)*z**power(indices, small) for indices in words(w))
            require(product(small, z, n, w) == direct, "matrix recurrence under wrap")
    print("PASS: actual finite products, rational interpolation and separate direct sums.")


def check_limits():
    v = dimensions(128)
    p = [1]+[0]*129
    for k in range(1, len(p)):
        for j in range(k, len(p)):
            p[j] += p[j-k]
    for w, q, minimum in ((76, 3, 663824), (100, 10, 7352046963), (128, 19, 8310838169128)):
        cap = sum(p[:w:2])-p[w]+(p[w+1]-p[w] if w % 2 == 0 else 0)
        penalty = sum(2*(r+1)**2*(w+1)*(2*w*(1 << r)+1) for r in range(2, q+1))
        require(v[w]-w % 2-cap-penalty == minimum, ("all-weight obstruction", w))
        print("PASS: W", w, "periods through", q, "and all scalar models; deficit", minimum)


if __name__ == "__main__":
    check_product()
    check_words()
    check_limits()
