"""Check the finite support estimates in ring-slope-deficit.md.

The general inequalities are proved in the note.  Here we check raw
integer word rows from the jet generator, before any cut is applied.
"""
from math import comb
from unittest.mock import patch

import verify_ring_edge_jets as jets


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def local_checks():
    for i in range(281):
        b = i % 7
        if b <= 3:
            for ell in range(2, i+1):
                if comb(i, ell) % 7:
                    require(8-ell+6*((i-ell) % 7) <= 1+6*b, ("jump", i, ell))
            for ell in range(i-2):
                if comb(i, ell+3) % 7:
                    require(5-ell+6*((i-3-ell) % 7) <= 1+6*b, ("gap", i, ell))
        require(not comb(i+3, 3) % 7 or b <= 3, ("J1", i))
        require(not comb(i+6, 6) % 7 or b == 0, ("J2", i))
    print("PASS: local binomial support through index 280.")


def raw_word_checks(w):
    tested = [0, 0]

    def inspect(row, degree, weight, denominator=1, *, reader, min_power=2):
        jets.check_grading(row, degree, weight, min_power)
        if denominator != 1:
            # Skip the integral. Only the endpoint row and the gap rows
            # are needed for the support bound.
            return {}
        endpoint = min_power == 1
        b = 0 if endpoint else (weight+1-degree) % 7  # u+3
        if b <= 3:
            for (k, word, mono), c in row.items():
                if not c % 7 or any(j % 7 > 3 for j in mono):
                    continue
                depth = 1+len(word)
                charge = b+sum(j % 7 for j in mono)
                require(7*depth-weight <= (6 if endpoint else 1)+6*charge,
                        (weight, "endpoint" if endpoint else "gap", mono, k, word))
                tested[int(not endpoint)] += 1
        return {}

    # The generator builds complete word rows before calling extract().
    # Intercept that final projection; return the same empty dictionary
    # for both endpoint and integral, which are not compared by this test.
    with patch.object(jets, "extract", inspect):
        jets.generate(w, reader=lambda word: 0, check_primitive=True)
    require(all(tested), ("empty test", w))
    print("Weight", w, ": checked", *tested, "nonzero endpoint and gap terms.")


def record_checks():
    for d in range(4, 10001):
        w = 3*d+(2 if d % 7 == 1 else 0)
        drop = (7*d-w-6+17)//18
        r = 3*w-7-2*drop
        w = 3*d
        gap = (4*d-1+17)//18
        correction = 1+(4*d-6+17)//18
        require(correction >= gap, ("correction", d))
        k = 3*w-2*gap
        require(9*max(r, k) <= 77*d, (d, r, k))
    print("PASS: rounding and both detectors through depth 10000.")


if __name__ == "__main__":
    local_checks()
    for weight in (8, 10, 11, 12):
        raw_word_checks(weight)
    record_checks()
