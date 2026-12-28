"""Physical half-turn -> one scalar -> ratio order (standard library).

    python -B kempe/lamp_link.py

The encoder traces crossed quadrilaterals by circle reflection. Numerical
midpoint integration of their horizontal endpoint is independent of the
exact rational lamp decoder. The inventory is known, its order is not.
"""
from cmath import rect
from fractions import Fraction as Q
from itertools import product
from math import fsum, pi, prod, sqrt

if __package__:
    from .random_lamp import Decoder, lamp
    from .unequal_clock import Clock
else:
    from random_lamp import Decoder, lamp
    from unequal_clock import Clock


def kappa(r):
    return (1+r)/(1-r)


def factor(r, x):
    """Real interior evaluation, not the physical unit-complex input."""
    k = kappa(r)
    q = (k-x)/(k+x)
    w = (1-x)/(1+x)
    assert q == (r+w)/(1+r*w)
    return q


def rods(word, H, step):
    """Pairs (long, short), even indices high, counting from 1."""
    if not word or H <= 0 or step <= 0 or not all(0 < r < 1 for r in word):
        raise ValueError("require positive H, step and ratios in (0,1)")
    lengths = []
    for j, r in enumerate(word, 1):
        long = (H+step*(j % 2 == 0))/(1+r)
        short = r*long
        if lengths and (lengths[-1][0] <= short or long <= lengths[-1][1]):
            raise ValueError("nonpositive signed spacing at an interface")
        lengths.append((long, short))
    return lengths


def horizontal(lengths, u):
    """Real part of N_last-L_1 for u=exp(i psi), using the crossed branch.

    In each cell place L at the local origin. The circles about S and M
    have intersections N_parallel and N. Reflect the former across SM,
    add the displacement N-L, and pass the direction S->N to the next cell.
    """
    direction = 1+0j
    displacements = []
    for long, short in lengths:
        S = -short*direction
        M = long*u*direction
        parallel = S+M
        axis = M-S
        N = S+(axis/axis.conjugate())*(parallel-S).conjugate()
        direction = (N-S)/long
        assert abs(abs(direction)-1) < 1e-12
        assert abs(M-N-short*u*direction) < 1e-12*long
        displacements.append(N.real)
    return fsum(displacements)


def rms(values):
    return sqrt(fsum(x*x for x in values)/len(values))


class Ruler:
    """Midpoint quadrature on [0,pi] with normalized measure d psi / pi."""

    def __init__(self, x, count=256):
        self.x = Q(x)
        if self.x <= 0 or count < 1:
            raise ValueError("require x>0 and a positive number of angles")
        w = float((1-self.x)/(1+self.x))
        self.inputs = tuple(rect(1, (i+0.5)*pi/count) for i in range(count))
        self.kernel = tuple(2*(1-w)*(u.real-w)/abs(u-w)**2 for u in self.inputs)

    def trace(self, word, H, step):
        lengths = [(float(a), float(b)) for a, b in rods(word, H, step)]
        return [horizontal(lengths, u) for u in self.inputs]

    def measure(self, values):
        if len(values) != len(self.inputs):
            raise ValueError("one horizontal reading required for each angle")
        return fsum(k*y for k, y in zip(self.kernel, values))/len(values)


def exact_score(word, x, H, step):
    """Independent exact continuation of the rod sum, including w=0."""
    word = tuple(map(Q, word))
    x, H, step = Q(x), Q(H), Q(step)
    w = (1-x)/(1+x)
    Z, J = Q(1), Q(0)
    for r, (long, _) in zip(word, rods(word, H, step)):
        # Z_j-r_j Z_(j-1) = w(1-r_j^2) Z_(j-1)/(1+r_j w).
        J += (1-w)*long*(1-r*r)*Z/(1+r*w)
        Z *= (r+w)/(1+r*w)
    qs = tuple(factor(r, x) for r in word)
    assert Z == prod(qs)
    assert J == H*(1-Z)+step*(lamp(qs)-(len(qs) % 2)*Z)
    return J


class OrderReader:
    """Single-scalar inverse with no access to the physical trace or true order."""

    def __init__(self, inventory, x, H, step):
        ratios = tuple(map(Q, inventory))
        x, H, step = Q(x), Q(H), Q(step)
        if not ratios or not all(0 < r < 1 for r in ratios):
            raise ValueError("require a nonempty inventory of ratios in (0,1)")
        if not 0 < x < min(map(kappa, ratios)) or min(H, step) <= 0:
            raise ValueError("require 0<x<min kappa and positive H, step")
        qs = tuple(factor(r, x) for r in ratios)
        self.decoder = Decoder(qs)
        self.from_q = dict(zip(qs, ratios))
        P = self.decoder.P
        self.offset = H*(1-P)-step*(len(qs) % 2)*P
        self.step = step
        self.bound = None if self.decoder.bound is None else step*self.decoder.bound

    def recover(self, J, tolerance=0):
        """Tolerance is a bound on the error of the integral J."""
        probability = (Q(J)-self.offset)/self.step
        result = self.decoder.recover(probability, Q(tolerance)/self.step)
        return tuple(self.from_q[q] for q in result)


def check_kernel(ruler):
    assert abs(fsum(ruler.kernel)/len(ruler.kernel)) < 1e-12
    assert abs(rms(ruler.kernel)-sqrt(2*ruler.x)) < 1e-12


def check_discrete(word, x, H, step):
    """Vertical events, with the kernel built in a different reference order."""
    reference = word[1:]+word[:1]
    assert reference != word
    x = Q(x)
    w = (1-x)/(1+x)
    P, coefficients = Q(1), []
    for r in reference:
        v = (1-w)*(1-r*r)*P/(1+r*w)
        coefficients.append(float(2*v/(1-r*r)))
        P *= factor(r, x)
    lengths = [(float(a), float(b)) for a, b in rods(word, H, step)]
    values, squares = [], []
    for node in Clock(reference).nodes:
        u = rect(1, node.psi)
        assert abs((u*prod((r+u)/(1+r*u) for r in word)).real) < 1e-12
        kernel = fsum(c*y for c, y in zip(coefficients, node.response[1:]))
        values.append(node.weight*kernel*horizontal(lengths, u))
        squares.append(node.weight*kernel**2)
    error = abs(fsum(values)-float(exact_score(word, x, H, step)))
    norm_error = abs(fsum(squares)-float(2*x*(1-P*P)))
    assert max(error, norm_error) < 1e-12
    return error, norm_error


def check_collision(H, step):
    a, b = Q(4, 5), Q(1, 2)
    words = ((a, a, b, b, b, b), (b, b, a, b, b, a))
    ordinary, changed = Ruler(1), Ruler(2)
    check_kernel(ordinary)
    check_kernel(changed)
    reader = OrderReader(sorted(words[0]), 2, H, step)
    assert reader.bound == Q(43, 756250)
    for word, numerator in zip(words, (156801, 154569)):
        trace = ordinary.trace(word, H, step)
        first = ordinary.measure(trace)
        tilted = changed.measure(trace)  # No new linkage run.
        assert exact_score(word, 1, H, step) == Q(201, 200)
        assert exact_score(word, 2, H, step) == Q(numerator, 151250)
        assert abs(first-201/200) < 1e-13
        assert abs(tilted-numerator/151250) < 1e-13
        assert reader.recover(tilted, Q(1, 10**12)) == word
        print(f"Same trace, two kernels: J(1)={first:.12f}  J(2)={tilted:.12f}")


def check_optimal(m, M, z):
    """z is a rational critical x. Check threshold and normalized gain."""
    m, M, z = Q(m), Q(M), Q(z)
    A = m+M
    low, high = (m-1)/(m+1), (M-1)/(M+1)
    left, right = (high, low, high), (low, high, high)
    assert 0 < z < m < M and 3*z*z+A*z == m*M

    def D(x):
        return (x+m)*(x+M)

    for j in range(1, 32):
        x = j*z/16
        p, r = (m-x)/(m+x), (M-x)/(M+x)
        assert (r-p)**2/(2*x) == 2*x*(M-m)**2/D(x)**2
        # Polynomial identity of degree four. The last factor is positive.
        assert z*D(x)**2-x*D(z)**2 == z*(x-z)**2*(x*x+2*(A+z)*x+(A+3*z)**2)
        if x < m:
            assert (p+r <= 1) == (x >= z)
            delta = exact_score(left, x, 1, Q(1, 8))-exact_score(right, x, 1, Q(1, 8))
            assert 8*delta == r-p
    assert factor(low, z)+factor(high, z) == 1
    return low, high


def check_family(ruler, alphabet, sizes, H, step):
    """Exhaust small inventories. Add both signs of the worst RMS noise mode."""
    check_kernel(ruler)
    worst = 0.0
    total = noisy = 0
    for n in sizes:
        for word in product(alphabet, repeat=n):
            reader = OrderReader(sorted(word), ruler.x, H, step)
            trace = ruler.trace(word, H, step)
            observed = ruler.measure(trace)
            exact = exact_score(word, ruler.x, H, step)
            worst = max(worst, abs(observed-float(exact)))
            assert reader.recover(exact) == word
            assert reader.recover(observed, Q(1, 10**12)) == word
            total += 1
            if reader.bound is None:
                continue
            # Set RMS to 90% of the strict half-gap budget. Here the
            # quadrature error is measured, not certified for arbitrary N.
            norm = sqrt(2*ruler.x)
            target = 0.45*float(reader.bound)/norm
            noise = [target*k/norm for k in ruler.kernel]
            assert abs(rms(noise)/target-1) < 1e-12
            for sign in (-1, 1):
                values = [f+sign*e for f, e in zip(trace, noise)]
                measured = ruler.measure(values)
                assert abs(measured-observed-sign*target*norm) < 1e-13
                assert reader.recover(measured, Q(46, 100)*reader.bound) == word
                noisy += 1
    return total, noisy, worst


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    H, step = Q(1), Q(1, 8)
    check_collision(H, step)
    critical = check_optimal(4, 10, 2)
    assert critical == (Q(3, 5), Q(9, 11))
    cases = [
        (2, critical, range(1, 7)),
        (Q(3, 4), check_optimal(Q(3, 2), Q(15, 4), Q(3, 4)), (5, 6)),
        (2, (Q(1, 2), Q(4, 5)), (5, 6)),
        # q=1/9,1/4,4/9 at x=2; three distinct, strictly separated levels.
        (2, (Q(3, 7), Q(7, 13), Q(21, 31)), (4, 5)),
    ]
    results = [check_family(Ruler(x), alphabet, sizes, H, step)
               for x, alphabet, sizes in cases]
    discrete = [check_discrete(word, x, H, step)
                for x, alphabet, _ in cases for word in product(alphabet, repeat=4)
                if len(set(word)) > 1]
    a, b = Q(4, 5), Q(1, 2)
    discrete.extend(check_discrete(word, x, H, step)
                    for word in ((a, a, b, b, b, b), (b, b, a, b, b, a), (b, a, a, b, a))
                    for x in (1, 2))
    print(f"{len(discrete)} reordered vertical projections: "
          f"max score/norm-squared errors {max(v for v, _ in discrete):.3g}, "
          f"{max(v for _, v in discrete):.3g}.")
    print(f"{sum(r[0] for r in results)} physical half-turns; "
          f"{sum(r[1] for r in results)} noisy scalar inversions.")
    print(f"Largest measured quadrature error: {max(r[2] for r in results):.3g}.")
    print("Odd/even lengths, repeated ratios and two exact binary thresholds passed.")


if __name__ == "__main__":
    main()
