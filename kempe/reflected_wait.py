"""Exact reflected-clock checks for independent positive waiting times.

    python -B kempe/reflected_wait.py

Only the Python standard library is used. A mixture is a sequence of
(probability, exponential mean) pairs. Use positive rational frequencies.
The reconstruction below is for exact data, not a noisy-data estimator.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt, prod


@dataclass(frozen=True)
class Gaussian:
    real: Q
    imag: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "real", Q(self.real))
        object.__setattr__(self, "imag", Q(self.imag))

    def __add__(self, z):
        return Gaussian(self.real+z.real, self.imag+z.imag)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __sub__(self, z):
        return Gaussian(self.real-z.real, self.imag-z.imag)

    def __mul__(self, z):
        return Gaussian(self.real*z.real-self.imag*z.imag,
                        self.real*z.imag+self.imag*z.real)

    def conj(self):
        return Gaussian(self.real, -self.imag)

    def norm2(self):
        return self.real*self.real+self.imag*self.imag

    def __truediv__(self, z):
        return self*z.conj()*Gaussian(1/z.norm2())


ONE, ZERO, I = Gaussian(1), Gaussian(0), Gaussian(0, 1)


def rational_sqrt(a):
    if a < 0:
        raise ValueError("negative radicand")
    x, y = isqrt(a.numerator), isqrt(a.denominator)
    if x*x != a.numerator or y*y != a.denominator:
        raise ValueError("input outside the rational-phase test class")
    return Q(x, y)


def exponential(mean):
    return ((Q(1), Q(mean)),)


def transform(law, omega):
    """E exp(i omega X) for an exponential mixture."""
    if (not law or any(p <= 0 or a <= 0 for p, a in law)
            or sum(Q(p) for p, _ in law) != 1):
        raise ValueError("use positive weights summing to one, and positive means")
    return sum((Gaussian(p)/Gaussian(1, -Q(omega)*a) for p, a in law), ZERO)


def observe(laws, omega):
    """Build each observed contrast directly using the signs of 2*S_j-T."""
    if not laws or omega <= 0:
        raise ValueError("require a nonempty chain and omega > 0")
    values = [transform(law, omega) for law in laws]

    def reading(j):
        return prod((x if i < j else x.conj() for i, x in enumerate(values)), start=ONE)

    return reading(0), {j: reading(j-1)-reading(j) for j in range(2, len(laws)+1, 2)}


def endpoints(chord):
    """Solve a-b=chord, |a|=|b|=1, Im(b/a)>0. No phase unwrapping."""
    square = chord.norm2()
    if not 0 < square < 4:
        raise ValueError("expected a strictly positive turn less than pi")
    offset = chord*Gaussian(Q(1, 2))
    midpoint = I*offset*Gaussian(rational_sqrt((4-square)/square))
    return midpoint+offset, midpoint-offset


def recover(n, omega, baseline, contrasts):
    """Return phases and single-frequency effective means, in chain order.

    The effective mean is the mean itself only for a single exponential.
    """
    if n < 1 or omega <= 0 or not baseline.norm2():
        raise ValueError("require n>=1, omega>0 and nonzero baseline")
    if set(contrasts) != set(range(2, n+1, 2)):
        raise ValueError("supply exactly C_2, C_4, ... through n")
    prefix = [ONE]+[None]*n
    for j in range(2, n+1, 2):
        prefix[j-1], prefix[j] = endpoints(contrasts[j]/baseline)
    last = baseline.conj()/baseline
    if n % 2:
        prefix[n] = last
    elif prefix[n] != last:
        raise ValueError("final chord disagrees with the baseline phase")
    phases = [b/a for a, b in zip(prefix, prefix[1:])]
    if any(z.norm2() != 1 or z.imag <= 0 for z in phases):
        raise ValueError("not a sequence of upper half-circle turns")
    return phases, [z.imag/((1+z.real)*Q(omega)) for z in phases]


def check_chain(laws, omega):
    baseline, contrasts = observe(laws, omega)
    phases, effective = recover(len(laws), omega, baseline, contrasts)
    prefix = ONE
    for j, (law, z, value) in enumerate(zip(laws, phases, effective), 1):
        phi = transform(law, omega)
        assert phi.real > 0 and phi.imag > 0
        assert z == phi/phi.conj()
        after = prefix*z
        if j % 2 == 0:
            chord = contrasts[j]/baseline
            assert chord == prefix-after
            assert endpoints(chord) == (prefix, after)
            # The other midpoint sign produces the reverse turn.
            assert (-prefix)/(-after) == z.conj()
        prefix = after
        mean = sum(p*a for p, a in law)
        weights = [p/(1+(omega*a)**2) for p, a in law]
        assert value == sum(q*a for q, (_, a) in zip(weights, law))/sum(weights)
        if len({a for _, a in law}) == 1:
            assert value == mean
        else:
            assert min(a for _, a in law) < value < mean
    assert prefix == baseline.conj()/baseline
    return effective


def check_independent():
    mixtures = [
        ((Q(1, 3), Q(1)), (Q(2, 3), Q(4))),
        ((Q(1, 5), Q(2, 3)), (Q(3, 5), Q(5)), (Q(1, 5), Q(17, 2))),
        ((Q(1, 2), Q(1, 1000)), (Q(1, 2), Q(1000))),
        exponential(Q(11, 13)),
    ]
    frequencies = [Q(1, 100), Q(1, 3), Q(1), Q(9, 2), Q(100)]
    total = 0
    for n in range(1, 10):
        pure = [exponential(Q((5*j+1)%7+1, (3*j+2)%5+1)) for j in range(n)]
        mixed = [mixtures[(3*j+1)%len(mixtures)] for j in range(n)]
        for laws in (pure, mixed):
            values = [check_chain(laws, w) for w in frequencies]
            for j, law in enumerate(laws):
                if len(law) > 1:
                    assert all(a[j] > b[j] for a, b in zip(values, values[1:]))
            total += len(values)
    print(f"Independent chains: {total} exact recoveries (N=1..9, 5 frequencies).")
    laws = [exponential(x) for x in (1, 2, 3, 4, 5)]
    y, readings = observe(laws, Q(1))
    assert set(readings) == {2, 4}
    _, means = recover(5, Q(1), y, readings)
    print("N=5, omega=1, C_2 and C_4 plus baseline:", list(map(str, means)))


def check_single_frequency():
    # Same complex phi at omega=1; the actual means differ.
    means = [1, 2, 3, 4]
    delta = [-2, 15, -30, 17]
    assert delta == [(1+a*a)*c for a, c in zip(means, (-1, 3, -3, 1))]
    laws = [[(Q(1, 4)+sign*Q(c, 200), Q(a)) for a, c in zip(means, delta)]
            for sign in (1, -1)]
    x, y = laws
    assert transform(x, 1) == transform(y, 1)
    assert transform(x, 2) != transform(y, 2)
    average = [sum(p*a for p, a in law) for law in laws]
    assert average == [Q(253, 100), Q(247, 100)]
    assert (observe([exponential(2), x, exponential(3)], 1)
            == observe([exponential(2), y, exponential(3)], 1))
    print("Single-frequency mixture ambiguity: means", *map(str, average))


def check_dependence():
    """Full bivariate polynomial certificate; no sampling of frequencies."""
    A, B = (1, 2, 3), (4, 5, 6)
    U = (1, -2, 1)
    delta = [[(a*a-b*b)*x*y for b, y in zip(B, U)] for a, x in zip(A, U)]

    # Multiply sum delta_ij / [(1-a_i*s)(1-b_j*t)] by all six factors.
    # The nine integer coefficients of the result equal those of 4(t^2-s^2).
    def omit(xs, i):
        y, z = xs[:i]+xs[i+1:]
        return (1, -y-z, y*z)

    num = [[sum(x*omit(A, i)[k]*omit(B, j)[l]
                for i, row in enumerate(delta) for j, x in enumerate(row))
            for l in range(3)] for k in range(3)]
    assert num == [[0, 0, 4], [0, 0, 0], [-4, 0, 0]]
    for sign in (1, -1):
        # Coefficients after t=+s (sum) and t=-s (difference).
        assert all(sum(num[k][l]*sign**l for k in range(3) for l in range(3)
                       if k+l == degree) == 0 for degree in range(5))
    # Neither coordinate-axis restriction vanishes identically.
    assert num[2][0] and num[0][2]

    for sign in (1, 0, -1):
        weights = [[Q(100+sign*x, 900) for x in row] for row in delta]
        assert min(map(min, weights)) >= Q(4, 225)
        assert sum(map(sum, weights)) == 1
        assert list(map(sum, weights)) == [Q(300-2*sign*x, 900) for x in U]
        assert list(map(sum, zip(*weights))) == [Q(300+2*sign*x, 900) for x in U]

        def expected(f, g):
            return sum(p*f(a)*g(b) for a, row in zip(A, weights) for b, p in zip(B, row))

        def first(x):
            return x

        def second(x):
            return 2*x*x  # second moment of an exponential with mean x

        def one(x):
            return 1

        assert expected(first, one) == 2 and expected(one, first) == 5
        assert expected(first, first) == 10
        assert expected(second, one) == Q(28, 3)-sign*Q(8, 900)
        assert expected(one, second) == Q(154, 3)+sign*Q(8, 900)
        # No linear correlation, but the actual waiting times are dependent
        # if sign is nonzero, not just the latent indices.
        assert expected(second, first)-5*expected(second, one) == -sign*Q(4, 45)
    print("Dependence: cleared numerator 4*(t^2-s^2); both diagonals vanish.")
    print("All three models have identical sum/difference laws, different marginals.")


def check_noise():
    # Swap means 1 and 2 before a common tail. Only C_2 can change.
    for n in (2, 3, 4, 5, 12, 22, 42):
        x = [exponential(1), exponential(2)]+[exponential(1)]*(n-2)
        y = [x[1], x[0]]+x[2:]
        baseline, a = observe(x, Q(1))
        other, b = observe(y, Q(1))
        assert baseline == other
        assert baseline.norm2() == Q(1, 10*2**(n-2))
        assert all(a[j] == b[j] for j in a if j != 2)
        gap2 = (a[2]-b[2]).norm2()
        assert gap2 == Q(2, 5)*baseline.norm2() == Q(1, 25*2**(n-2))
        centre = (a[2]+b[2])*Gaussian(Q(1, 2))
        assert (a[2]-centre).norm2() == (b[2]-centre).norm2() == gap2/4
    print("N=42: indistinguishable at absolute per-reading error", rational_sqrt(gap2/4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check_independent()
    check_single_frequency()
    check_dependence()
    check_noise()
