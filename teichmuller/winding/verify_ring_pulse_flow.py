"""Exact pulse-transport tests for the Hamiltonian clock (standard library).

Run python -B verify_ring_pulse_flow.py and python -B -O verify_ring_pulse_flow.py.
The input polynomial S_A is (4) of ring-clock-hamilton.md. We read its
monomials only. All propagation here uses the two endpoint derivatives
directly, not the leading-order recurrence being tested.

Represent epsilon^e t^n h^j by a rational coefficient at y=0. For K-log h
its value at y is that coefficient times V(y)^(8*n+w*e+j); for [b^j]S
the exponent is 8*(n+1)+w*e-j. Epsilon^2=0 and t is ordinary Taylor time.
Each coefficient row is a sparse dict {(epsilon degree, h degree): value}.
A second use of the same polynomial operations takes t instead of h.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial

from verify_ring_clock_hamilton import formulas


TAU = Q(3, 2)
WEIGHT = 8
DEGREE = 5
CANONICAL = formulas()[2]
ONE = {(0, 0): Q(1)}


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def add(row, key, value):
    total = row.get(key, 0)+value
    if total:
        row[key] = total
    else:
        row.pop(key, None)


def times(left, right, stop, result=None):
    if result is None:
        result = {}
    for (e, i), v in left.items():
        for (f, j), u in right.items():
            if e+f <= 1 and i+j <= stop:
                add(result, (e+f, i+j), v*u)
    return result


@cache
def shifted(power, stop):
    """Coefficients of (1-tau*h)^(-power), using exact binomial recurrence."""
    values = [Q(1)]
    for j in range(1, stop+1):
        values.append(values[-1]*TAU*(power+j-1)/j)
    return values


def initial_kernel(stop, w, m, gamma, noise):
    # log(q(h)/h) + log(1-tau*h)/6, with q'(h)=(1-tau*h)^(-1/3).
    q = [v/(i+1) for i, v in enumerate(shifted(Q(1, 3), stop))]
    log_q = [Q(0)]
    row = {}
    for j in range(1, stop+1):
        log_q.append(q[j]-sum(i*log_q[i]*q[j-i] for i in range(1, j))/Q(j))
        add(row, (0, j), log_q[j]-TAU**j/(6*j))
    require(row[0, 2] == -Q(5, 96) and (0, 1) not in row, "physical k_2")
    # Symmetric pulse, evaluated at the midpoint y+h/2. Add arbitrary
    # higher even terms: the linearized flow must not use them at the front.
    for index, coefficient in ((m, gamma), (m+2, noise), (m+4, -2*noise)):
        if index <= stop:
            for k, v in enumerate(shifted(w+index, stop-index)):
                add(row, (1, index+k), coefficient*v/(2**k))
    return row


def check_symmetric(row, n, stop, w):
    reflected = {}
    for (e, j), value in row.items():
        require(2 <= j <= stop, ("normalization", n, e, j, value))
        for i, scale in enumerate(shifted(j+WEIGHT*n+w*e, stop-j)):
            add(reflected, (e, i+j), (-1)**j*value*scale)
    require(reflected == row, ("endpoint symmetry", n, stop))


def hamiltonian(kernel, w):
    """Re-evaluate every monomial of S_A, including its variations and C_0."""
    n = len(kernel)-1
    variables = {}
    result = {}
    for monomial, scalar in CANONICAL.items():
        term = ONE
        for var in monomial:
            if var == "b":
                continue
            if var not in variables:
                j, order = {"a": 2, "c": 4, "d": 6}[var[0]], int(var[1:])
                values = {}
                for i, row in enumerate(kernel):
                    for e in (0, 1):
                        power = j+WEIGHT*i+w*e
                        factor = shifted(power, order)[order]*factorial(order)
                        add(values, (e, i), factor*row.get((e, j), 0))
                variables[var] = values
            term = times(term, variables[var], n)
        for e in (0, 1):
            add(result, (e, monomial.count("b")), scalar*term.get((e, n), 0))
    return result


def append_powers(powers, kernel, n, stop, w, left):
    """Keep ordinary powers of h*K_y and h*K_y' as two distinct time series."""
    first = {(0, 0): Q(-1 if left else 1)} if not n else {}
    for (e, j), value in kernel.items():
        add(first, (e, j), (-j if left else j)*value)
        if left and j < stop:
            add(first, (e, j+1), TAU*(j+n*WEIGHT+e*w)*value)
    powers[0].append({} if n else ONE)
    powers[1].append(first)
    for d in range(2, len(powers)):
        out = {}
        for i in range(n+1):
            times(powers[d-1][i], powers[1][n-i], stop, out)
        powers[d].append(out)


def source_term(out, left, right, n, stop, w, i, e, d, value):
    """Add s_{i,e,d} times both endpoint powers, to order t^n."""
    if not value:
        return
    for (f, j), v in left[d][n-i].items():
        if e+f <= 1 and j-d <= stop:
            add(out, (e+f, j-d), value*v)
    # Right coefficient is evaluated at y+h, not at fixed y.
    shift = shifted(WEIGHT*(i+1)+e*w-d, stop+d)
    for (f, j), v in right[d][n-i].items():
        if e+f <= 1 and j-d <= stop:
            for k in range(stop+d-j+1):
                add(out, (e+f, j-d+k), value*v*shift[k])


def add_field(out, left, right, n, stop, w, rows):
    for i, row in enumerate(rows):
        for (e, degree), value in row.items():
            source_term(out, left, right, n, stop, w, i, e, degree, value)


def normalize_extra(left, right, n, stop, w, extra):
    """Artificial odd powers, starting at t^1. Not claimed to be Lie cuts.

    At each order solve the triangular equations for all even coefficients:
    adding c*b^(2j) changes the pole h^(-2j) by exactly 2c. Check every
    remaining odd and even forbidden term separately.
    """
    out = {}
    extra.append({})
    if not n:
        return out
    d = len(left)-1
    top = Q((-1)**(n+1)*(n+1), n+2)
    extra[n][0, d] = top
    add_field(out, left, right, n, stop, w, extra)
    for e in (0, 1):
        for j in range(d-1, -1, -2):
            value = -out.get((e, -j), Q(0))/2
            if value:
                extra[n][e, j] = value
                source_term(out, left, right, n, stop, w, n, e, j, value)
    require(all(j >= 2 for _, j in out), ("artificial normalization", d, n))
    return out


def evolve(w, m, gamma, noise, orders, degree):
    # One step can lose at most 'degree' h powers. The final row retains
    # m+2 coefficients even though the predicted front is much earlier.
    size = m+2+orders*degree
    kernel = [initial_kernel(size, w, m, gamma, noise)]
    left, right = ([[] for _ in range(degree+1)] for _ in range(2))
    actual, extra, total = [], [], []
    check_symmetric(kernel[0], 0, size, w)
    for n in range(orders):
        stop = size-(n+1)*degree
        append_powers(left, kernel[n], n, stop+degree, w, True)
        append_powers(right, kernel[n], n, stop+degree, w, False)
        actual.append(hamiltonian(kernel, w))
        rhs = {}
        add_field(rhs, left, right, n, stop, w, actual)
        require(all(j >= 2 for _, j in rhs), ("physical normalization", n))
        field = actual[n].copy()
        if degree > DEGREE:
            changes = normalize_extra(left, right, n, stop, w, extra)
            for key, value in changes.items():
                add(rhs, key, value)
            for key, value in extra[n].items():
                add(field, key, value)
        total.append(field)
        row = {key: value/(n+1) for key, value in rhs.items()}
        check_symmetric(row, n+1, stop, w)
        kernel.append(row)
    return kernel, actual, total


def moving_point(fields, w):
    """Independently transport the marked point V,b and contact coordinate z."""
    v = ONE.copy()
    b = {(0, 0): -Q(1, 4)}
    z = {}
    for n in range(len(fields)):
        @cache
        def power(index, exponent):
            if not exponent:
                return ONE
            if exponent == 1:
                return (v, b)[index]
            mid = exponent//2
            return times(power(index, mid), power(index, exponent-mid), n)

        updates = [{}, {}, {}]
        for i in range(n+1):
            for (e, d), val in fields[i].items():
                a = WEIGHT*(i+1)+w*e-d
                require(a >= 0, ("point power", i, d, e))
                # V_dot = -tau V^2 S_b, b_dot = S_y, z_dot = S-b S_b.
                for dst, alpha, degree, factor in (
                    (0, a+2, d-1, -TAU*d), (1, a+1, d, TAU*a), (2, a, d, 1-d)
                ):
                    if not factor:
                        continue
                    row = times(power(0, alpha), power(1, degree), n-i)
                    for f in range(2-e):
                        add(updates[dst], (e+f, n+1),
                            val*factor*row.get((f, n-i), 0)/(n+1))
        for coord, update in zip((v, b, z), updates):
            coord.update(update)
        power.cache_clear()
    return v, b, z


def tangent(row, order):
    return {j: factorial(order)*v for (e, j), v in row.items() if e}


def check_transport(w, m, gamma, noise, count, degree):
    kernel, actual, total = evolve(w, m, gamma, noise, count, degree)
    require(all(isinstance(v, Q) for row in kernel+total for v in row.values()),
            "non-rational coefficient")
    require(not any(e for row in total for e, _ in row), ("field tangent", degree))
    u = actual[0][0, DEGREE]
    require(u == -Q(5, 16) and actual[0][0, 4] == -TAU*(WEIGHT-DEGREE)*u/2,
            "physical leading two coefficients")
    require(actual[1].get((0, DEGREE), 0) != 0, "physical field must vary with time")
    v, b, z = moving_point(total, w)
    require(v.get((0, 1)) == TAU*Q(79605, 512), "weight-8 physical position")
    require(all(not e for coord in (v, b, z) for e, _ in coord), "point tangent")
    # Compare runs of different degree/order only on their common range.
    rows = [{j: value for j, value in tangent(row, k).items() if j <= m+2}
            for k, row in enumerate(kernel)]
    expected = gamma
    for k, row in enumerate(rows):
        j = m-k*(DEGREE-1)
        require(j > WEIGHT, "outside the requested range")
        if degree >= 2*(DEGREE-1) and k >= 2:
            continue  # Intentional negative control; checked below.
        require(min(row) == j and row[j] == expected, ("leading", degree, k, row[j], expected))
        require(row[j+1] == expected*TAU*(w+k*WEIGHT+j)/2,
                ("next symmetry term", degree, k))
        # This is the only use of the transport prediction; all ansatz-free
        # coefficients and leading exponents have already been computed.
        expected *= TAU*u*(DEGREE*(w+k*WEIGHT+j)+j*(WEIGHT-DEGREE))
    return rows, total


def check_time_change(base, variant, fields, w, m, gamma, degree):
    require(base[1] == variant[1], ("initial field", degree))
    top = fields[1][0, degree]
    require(top and fields[1][0, degree-1] == -TAU*(2*WEIGHT-degree)*top/2,
            ("high-degree normalization", degree))
    change = variant[2].copy()
    for j, v in base[2].items():
        add(change, j, -v)
    index = m-(degree-1)
    require(min(change) == index, ("time-dependent correction order", degree))
    require(change[index] == TAU*gamma*top*(degree*w+2*WEIGHT*m),
            ("time-dependent correction coefficient", degree))
    if degree < 2*(DEGREE-1):
        require(index > min(base[2]), "subleading change")
    else:
        require(index == min(base[2]) and base[2][index] != variant[2].get(index),
                "negative control did not change the leading coefficient")
    print(f"degree {degree}: first difference of second time derivatives at h^{index}:",
          change[index])


def main():
    w, m, gamma, noise = 238, 26, Q(7, 5), -Q(2, 3)
    base, _ = check_transport(w, m, gamma, noise, 4, 5)
    altered, fields = check_transport(w, m, gamma, noise, 4, 7)
    check_time_change(base, altered, fields, w, m, gamma, 7)
    print("PASS: actual A and normalized degree 7; h orders:", [min(r) for r in base])
    print("Leading derivatives:", ", ".join(str(row[min(row)]) for row in base))
    clean, _ = check_transport(w, m, gamma, Q(0), 4, 7)
    for k, (before, after) in enumerate(zip(clean, altered)):
        first = min(j for j in before.keys() | after.keys() if before.get(j) != after.get(j))
        require(first == m+2-k*(DEGREE-1), ("higher pulse term", k, first))
    print("PASS: pulse tail first changes order m+2-4k, for k=0..4.")
    excessive, fields = check_transport(w, m, gamma, noise, 2, 9)
    check_time_change(base, excessive, fields, w, m, gamma, 9)
    more, _ = check_transport(37, 22, -Q(3, 2), Q(1, 11), 3, 7)
    require([min(row) for row in more] == [22, 18, 14, 10], "second pulse")
    # A low pulse *does* change K's low-order jets and then the moving point.
    # This check would fail if those feedback terms were silently discarded.
    _, _, low = evolve(17, 2, Q(1), Q(0), 2, 5)
    require(any(e for e, _ in low[0]), "low input field variation lost")
    require(any(e for row in moving_point(low, 17) for e, _ in row),
            "low input point variation lost")
    print("PASS: second pulse, feedback control and degree-9 negative control.")
    print("Finite formal tests, not a proof for arbitrary Lie fields or time orders.")


if __name__ == "__main__":
    main()
