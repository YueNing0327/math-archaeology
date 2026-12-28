"""Fixed-weight swap barriers and mirror locking on odd rings.

Python 3.11+, no third-party packages. Run alongside the other ring scripts.
  python -B verify_ring_lock.py            # local traps, symmetry, mountain passes
  python -B verify_ring_lock.py --global   # also certify the eight endpoint pairs
See ring-lock.md. Pass heights refer to the discrete scores, not physical time.
"""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as Q
from math import comb

from verify_ring import (UNIT, as_word, costs, enclose, exact_powers, necklaces,
                         product_score)
from verify_ring_search import (SCALE, accelerated, portable, prepare, rotations,
                                surrogate)
from verify_ring_trials import from_gaps, packed, split
from verify_winding import require, show


def orbit(s):
    return rotations(s) | rotations(s[::-1])


def canonical(s):
    return min(orbit(s))


def mirror(s):
    return s[::-1] in s+s


def shift_distance(s):
    a = int(s, 2)
    return min((a ^ int(s[j:]+s[:j], 2)).bit_count() for j in range(1, len(s)))


def swap(s, i, j):
    require(s[i] == "1" and s[j] == "0", "not a cross-color swap")
    t = list(s)
    t[i], t[j] = "0", "1"
    return "".join(t)


def field(s, w):
    ones = [i for i, bit in enumerate(s) if bit == "1"]
    return [sum(w[i-j] for j in ones) for i in range(len(s))]


def score(s, w):
    f = field(s, w)
    return max(x for x, c in zip(f, s) if c == "1")-min(
        x for x, c in zip(f, s) if c == "0")


def neighbors(s, w, adjacent=False):
    """Integer scores of ALL swaps; rows use w[0]=0, not the corrected diagonal."""
    k = len(s)
    f = field(s, w)
    ones = [i for i, bit in enumerate(s) if bit == "1"]
    zeros = [i for i, bit in enumerate(s) if bit == "0"]
    for i in ones:
        for j in zeros:
            if adjacent and (i-j) % k not in (1, k-1):
                continue
            hi, lo = f[j]-w[j-i], f[i]+w[i-j]
            for r in ones:
                if r != i:
                    h = f[r]+w[r-j]-w[r-i]
                    if h > hi:
                        hi = h
            for r in zeros:
                if r != j:
                    h = f[r]+w[r-j]-w[r-i]
                    if h < lo:
                        lo = h
            yield hi-lo, i, j


def uniform_errors(k, weights, width):
    """For t>=50, bound |2 E - 2 t - score| on every balanced word."""
    h = Q(sum(abs(a)+width for a in weights[1:]), 2*UNIT)
    require(k <= 81 and h < 24, "geometric range")
    d, z, c = Q(1, 2**50), Q(75), Q(1, 21)
    b_in = (k-1)*d*d/(2*(c-d*d))
    b_out = k*d/(2*(1-d))
    err = 4*z/3*(d/((1-d)*(1-2*d)) +
                 d*d*(k-1)/c/((1-d*d/c)*(1-2*d*d/c)))
    require(h+b_out < 25 and 2*max(b_in, err) < Q(1, 10**12), "physical error")
    # Score difference > 3e-12 remains strict for E; include both rounding errors.
    return (k-2)*width+3*(UNIT//10**12)


def small():
    """For every small chiral class, exhibit a descent or check every neighbor."""
    tied = ("00010101011", "00010110011")
    for k in range(3, 22, 2):
        w, e, _ = costs(k)
        slack = uniform_errors(k, w, e)
        count, chiral = 0, 0
        classes, traps = [], []
        for mask in necklaces(k, k//2):
            count += 1
            s = as_word(mask, k)
            if min(rotations(s[::-1])) < s:
                continue
            a = score(s, w)
            classes.append((a, s))
            if mirror(s):
                continue
            chiral += 1
            minimum = None
            for v, i, j in neighbors(s, w):
                if v < a-slack:
                    require(score(swap(s, i, j), w) == v, "bad descent witness")
                    break
                if minimum is None or v < minimum:
                    minimum = v
            else:
                require(minimum > a+slack, ("unresolved local minimum", s))
                traps.append((s, minimum-a))
        require(count*k == comb(k, k//2), "incomplete necklace enumeration")
        if k < 11:
            classes.sort()
            require(all(y[0]-x[0] > (k-2)*e for x, y in zip(classes, classes[1:])),
                    "possible earlier tie")
        if k == 11:
            a, b = tied
            require(b not in orbit(a) and not mirror(a) and not mirror(b), "equivalent")
            p = exact_powers(a, w, e)
            require(p == exact_powers(b, w, e), "unequal exponent vectors")
            below = sum(v < score(a, w)-slack for v, _ in classes)
            require(below == 7, "tie position")
            print("k=11 exact equal scores after seven lower classes:", a, b, "powers", p)
        require(len(traps) == (3 if k == 21 else 0), "chiral trap count")
        print(f"k={k} dihedral={len(classes)} chiral={chiral} strict-chiral={len(traps)}")
        for s, gain in sorted(traps):
            print("  local minimum", s, "least swap cost",
                  show(enclose(gain, k//2, e)-enclose(0, k//2, e), 13))


def winner(k):
    """From the full-search table; these are not supplied to a local optimizer."""
    if k <= 65:
        b = sum(k >= r for r in (13, 27, 41, 55))
        return packed(k, b)
    return split(k, 3 if k < 75 else 4, 2, 1)


def endpoints(k):
    if k == 67:
        second = packed(k, 4)
    elif k == 69:
        second = split(k, 4, 2, 1)
    elif k <= 75:
        second = packed(k, 5)
    else:
        second = split(k, 5, 2, 1)
    return canonical(winner(k)), canonical(second)


def locks():
    for k in range(3, 82, 2):
        s = winner(k)
        require(mirror(s), "not mirror symmetric")
        r = shift_distance(s)
        require(r == (2 if k <= 11 else 4 if k <= 65 else 6 if k <= 73 else 10),
                ("wrong shift separation", k, r))
        can_swap = any(mirror(swap(s, i, j)) for i in range(k) if s[i] == "1"
                       for j in range(k) if s[j] == "0")
        require(can_swap == (r <= 4), "mirror criterion")
    print("Mirror-preserving swap exists for winners up to 65; none at 67..81.")
    # Independent finite tests of the long-tail split formula.
    for h in range(3, 26):
        k = 8*h+31
        for n in (k, k+2, k+24):
            s = split(n, h, 2, 1)
            require(shift_distance(s) == 2*min(2*h-3, 6), "split autocorrelation")


def rank_endpoints():
    """Use the trial runner-up as a screen. No candidates are assumed optimal."""
    from shutil import which
    tasks = {}
    for k in range(67, 82, 2):
        w, _, _, chords, h = prepare(k)
        a, b = endpoints(k)
        cap = surrogate(b, w)+2*(k-2)+SCALE//100000
        tasks[k] = w, cap, b, chords, h
    if which("pwsh"):
        out = accelerated(tasks)
    else:
        out = {k: portable(k, *task[:2]) for k, task in tasks.items()}
    for k, (_, _, words) in out.items():
        a, b = endpoints(k)
        require(words == orbit(a) | orbit(b), ("extra near-leader", k))
        require(product_score(a, tasks[k][3]).hi < product_score(b, tasks[k][3]).lo,
                "leader order")
        print(f"Global k={k}: exactly two orbits through the runner-up budget.")


def pass_certificate(k):
    """Adjacent-swap path upper bound and arbitrary-swap cut lower bound."""
    w, e, chords = costs(k)
    slack = uniform_errors(k, w, e)
    a, b = endpoints(k)
    gaps = [2,4,2,2,4,2,2,2,4,2] if k < 75 else [2,2,2,2,4,2]
    gate = canonical(from_gaps(k, gaps))
    require(mirror(a) and mirror(b) and not mirror(gate), "gate chirality")
    peak, low, high = (score(s, w) for s in (gate, a, b))
    require(peak > high+slack and high > low+slack, "critical values")
    for s in (a, b):
        require(min(v for v, _, _ in neighbors(s, w)) > score(s, w)+slack,
                "not a strict trap")

    # Closed set below the proposed pass. Check EVERY single swap at its
    # boundary. Even a near tie must belong to this same dihedral orbit.
    basin, todo = {a}, [a]
    exits = 0
    while todo:
        x = todo.pop()
        for v, i, j in neighbors(x, w):
            if v > peak+slack:
                continue
            y = canonical(swap(x, i, j))
            if v >= peak-slack:
                require(y == gate, "a second pass or an unresolved tie")
                exits += 1
                continue
            if y not in basin:
                basin.add(y)
                todo.append(y)
    require(b not in basin and exits > 0, "no barrier")

    # Independently look for an adjacent-only path and lift it back to
    # labelled words. No rotations or reflections count as free moves.
    queue = deque([(a, ())])
    reached = {a}
    while queue:
        x, path = queue.popleft()
        if canonical(x) == b:
            break
        for v, i, j in neighbors(x, w, adjacent=True):
            if v > peak+slack:
                continue
            y = swap(x, i, j)
            rep = canonical(y)
            if rep in reached or (rep != gate and v >= peak-slack):
                continue
            queue.append((y, path+((i,j),)))
            reached.add(rep)
    else:
        raise ArithmeticError("adjacent path not found")
    x = a
    peaks = []
    for i, j in path:
        require((i-j) % k in (1, k-1), "not an adjacent swap")
        x = swap(x, i, j)
        if score(x, w) >= peak-slack:
            peaks.append(canonical(x))
    require(canonical(x) == b and peaks == [gate], "path witness")

    best, runner, saddle = (product_score(s, chords) for s in (a, b, gate))
    gap, rise = runner-best, saddle-best
    for iv, raw in zip((best, runner, saddle), (low, high, peak)):
        check = enclose(raw, k//2, e)
        require(iv.lo <= check.hi and check.lo <= iv.hi, "product vs sum")
    print(f"k={k} lower component={len(basin)} dihedral orbits, "
          f"adjacent path={len(path)} steps")
    print("  score gap", show(gap, 14), "pass rise", show(rise, 14),
          "ratio", show(rise/gap, 4))
    print("  start", a, "swaps (1->0, zero-based)", *path)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--global", dest="rerank", action="store_true",
                        help="rerun global search for both endpoints (slower)")
    args = parser.parse_args()
    small()
    locks()
    if args.rerank:
        rank_endpoints()
    for k in range(67, 82, 2):
        pass_certificate(k)
    print("PASS: strict local and path comparisons include finite-domain slack at t>=50.")


if __name__ == "__main__":
    main()
