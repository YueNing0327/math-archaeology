"""Finite exact tests for the implicit substitution and its tangent map."""
from fractions import Fraction as Q


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


N = 18
ONE = [Q(i == 0) for i in range(N+1)]
ZERO = [Q(0)]*(N+1)


def series_sum(*rows):
    return [sum(column) for column in zip(*rows)]


def scale(f, a):
    return [a*x for x in f]


def mul(*rows):
    answer = ONE
    for f in rows:
        answer = [sum(answer[j]*f[i-j] for j in range(i+1)) for i in range(N+1)]
    return answer


def shift(f):
    return [Q(0)] + f[:-1]


def theta(f):
    return [i*x for i, x in enumerate(f)]


def power(f, a):
    # f * theta(g) = a g * theta(f).
    require(f[0] == 1, "unit")
    g = ONE[:]
    for n in range(1, N+1):
        g[n] = sum(((a+1)*i-n)*f[i]*g[n-i] for i in range(1, n+1))/n
    return g


def compose(f, g):
    require(not g[0], "zero constant")
    value = ZERO[:]
    for coeff in reversed(f):
        value = mul(value, g)
        value[0] += coeff
    return value


def kernels():
    h, r = [Q(1)], [Q(1)]
    for i in range(1, N+1):
        h.append(h[-1]*Q((6*i-5)*(6*i-3)*(6*i-1), 24*i))
        r.append(r[-1]*Q(2*(3*i)*(3*i-1)*(3*i-2), 6*i+1))
    inv = power(h, -1)
    phi = [v/(1-2*i) for i, v in enumerate(inv)]
    return h, r, phi


def test(a, s, phi, j, dp, dj):
    # Fixed-point recurrence in x. Track the change in z(x) explicitly.
    z, dz = ZERO[:], ZERO[:]
    dphi = [(i+1)*v for i, v in enumerate(phi[1:])] + [Q(0)]
    for _ in range(N+1):
        p = compose(phi, z)
        pd = series_sum(compose(dp, z), mul(compose(dphi, z), dz))
        z, dz = shift(mul(p, p)), scale(shift(mul(p, pd)), 2)
    df = [(i+1)*v for i, v in enumerate(j[1:])] + [Q(0)]
    u = mul(power(p, a), compose(j, z))
    du = series_sum(scale(mul(power(p, a-1), pd, compose(j, z)), a),
                    mul(power(p, a), series_sum(compose(dj, z), mul(compose(df, z), dz))))
    invs = power(s, -1)
    h = mul(invs, j)
    dh = series_sum(mul(invs, dj), mul(j, series_sum(dp, scale(theta(dp), -2))))
    corr = mul(dp, series_sum(scale(j, a), scale(theta(j), 2)))
    symbol = series_sum(mul(invs, dj), corr)
    g = mul(dp, j)
    for n in range(N+1):
        q = 2*n+a-1
        p0 = power(phi, q)
        p1 = power(phi, q-1)
        require(u[n] == mul(p0, h)[n], ("residue", a, n))
        require(du[n] == mul(p0, dh)[n]+q*mul(p1, dp, h)[n], ("tangent", a, n))
        require(du[n] == mul(p0, symbol)[n], ("compressed", a, n))
        # Do not replace the external n by n-j in q.
        require(q*mul(p1, invs, g)[n] == mul(p0, series_sum(scale(g, a-1), scale(theta(g), 2)))[n],
                ("theta transport", a, n))
    print("PASS: inverse, derivative, residue and index shift through", N, "a =", a)


if __name__ == "__main__":
    S, R, phi = kernels()
    test(Q(212), S, phi, mul(S, theta(S)), shift(S), theta(R))
    test(Q(214)+Q(4, 3), S, phi, mul(S, R), shift(theta(R)), S)
