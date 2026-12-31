"""Exact independent checks for README.md. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
import json


def insist(condition, context):
    if not condition:
        raise AssertionError(context)


def pair_grid(speeds):
    return {x + y for x, y in combinations_with_replacement(speeds, 2)}


def minimum_numerator(speeds, m, q):
    residues = [(m * w) % q for w in speeds]
    return min(min(residues), q - max(residues))


def circle_peak(exponents):
    """Independent oracle: all possible crossing/apex denominators; reflect at 1/2."""
    speeds = [1 << e for e in exponents]
    insist(speeds[0] == 1, exponents)
    num, den = 0, 1
    phases = set()
    for q in sorted(pair_grid(speeds)):
        # Speed one limits the numerator from below for candidates that can tie.
        for m in range(max(1, (q * num + den - 1) // den), q // 2 + 1):
            value = minimum_numerator(speeds, m, q)
            comparison = value * den - num * q
            if comparison > 0:
                num, den = value, q
                phases.clear()
            if comparison >= 0:
                phases.update((F(m, q), F(q - m, q)))
    return F(num, den), phases


def cell_peak(exponents, p, length):
    """Oracle on a closed binary cell; includes endpoints even if nonstationary."""
    speeds = [1 << e for e in exponents]
    scale = 1 << length
    candidates = {(p, scale), (p + 1, scale)}
    for q in pair_grid(speeds):
        for m in range((p * q + scale - 1) // scale, (p + 1) * q // scale + 1):
            candidates.add((m, q))
    values = {F(m, q): F(minimum_numerator(speeds, m, q), q) for m, q in candidates}
    best = max(values.values())
    return best, {t for t in values if values[t] == best}


@lru_cache(None)
def parity_table(length):
    """Run actual integer trajectories. No affine recurrence used to infer intercept."""
    scale = 1 << length
    starts = (1 << 20) + 137
    table = [None] * scale
    for x in range(starts, starts + scale):
        y, word, odd = x, 0, 0
        for _ in range(length):
            bit = y % 2
            word = 2 * word + bit
            odd += bit
            y = (3 * y + 1) // 2 if bit else y // 2
        insist(table[word] is None, ("parity collision", length, word))
        table[word] = (odd, scale * y - 3**odd * x)
    return table


def survivors(exponents, d, length):
    """Read margin directly from midpoint residues, not from a bit pattern."""
    q = 1 << (length + 1)
    D = 1 << d
    threshold = (D - 1) * q
    answer = {}
    for p, observations in enumerate(parity_table(length)):
        for e in exponents:
            residue = ((2 * p + 1) << e) % q
            if min(residue, q - residue) * 2 * D <= threshold:
                break
        else:
            answer[p] = observations
    return answer


def multiply(factors):
    result = Counter({0: 1})
    for exponents in factors:
        updated = Counter()
        for i, count in result.items():
            for j in exponents:
                updated[i + j] += count
        result = updated
    return result


def predicted_histogram(gaps, length):
    d, n = min(gaps), len(gaps) + 1
    chains = [1]
    for g in gaps:
        if g == d:
            chains[-1] += 1
        else:
            chains.append(1)
    odd_chains = sum(c % 2 for c in chains)
    shift = (n * d - odd_chains * (d - 2)) // 2
    return multiply([(shift,)] + [(0, 1)] * (length - n * d - odd_chains)
                    + [(0, d - 1)] * odd_chains)


def sharp_radius(d, k):
    D = 1 << d
    a = F(1, 2 * D - 1)
    r = F(1, (2 * D)**k)
    return (1 - a + a * r) / (D + r)


def general_cases():
    history = Counter()
    for mask in range(1, 1 << 15):
        exponents = [0] + [i + 1 for i in range(15) if mask & (1 << i)]
        gaps = [y - x for x, y in zip(exponents, exponents[1:])]
        d, n = min(gaps), len(exponents)
        if exponents[-1] > (10 if d == 1 else 13 if d == 2 else 15):
            continue
        peak, _ = circle_peak(exponents)
        r = 1 - 2 * peak
        lower = F(1, (1 << d) + 1)
        aligned = all(g % d == 0 for g in gaps[gaps.index(d):])
        insist(lower <= r and (r == lower) == aligned, ("best", gaps, r))
        if d >= 2:
            upper = sharp_radius(d, n - 2)
            worst = gaps == [d] + [d + 1] * (n - 2)
            insist(r <= upper and (r == upper) == worst, ("worst", gaps, r))
            history["d_at_least_two"] += 1
        history["schedules"] += 1
        length = exponents[-1] + d + 1
        if length <= 13:
            rows = survivors(exponents, d, length)
            hist = Counter(o for o, _ in rows.values())
            insist(hist == predicted_histogram(gaps, length), ("law", gaps, length))
            history["laws"] += 1
            history["midpoints"] += 1 << length
        if mask % 16 == 0 and length <= 11:
            rows = survivors([1 + i for i in exponents], d, length + 2)
            hist = Counter(o for o, _ in rows.values())
            insist(hist == predicted_histogram(gaps, length + 2), ("padded", gaps))
            history["padded_laws"] += 1
    return dict(history)


def short_gap_cases(d, n):
    m, D = n - 2, 1 << d
    length = n * (d + 1) - 1
    scale = 1 << length
    a = F(3**d, 2 * D)
    b = 2 * a - 1
    delta = ((F(3, 2 * D) - 1) * b / D + (1 - a / D) * F(1, 2 * D)
             + (a - 1) * (b + a / D) + (1 - 3 * a / D) * b) / 4
    expected_law = multiply([(d, d + 1)] + [(1, d)] * m)
    results = []
    for k in range(m + 1):
        gaps = [d + 1] * (m - k) + [d] + [d + 1] * k
        e = list(accumulate(gaps, initial=0))
        rows = survivors(e, d, length)
        observed_law = Counter(o for o, _ in rows.values())
        insist(observed_law == expected_law, ("short law", d, n, k))
        peak, phases = circle_peak(e)
        insist(1 - 2 * peak == sharp_radius(d, k), ("peak", gaps))
        insist(len(phases) == 2**(m - k + 1), ("phases", gaps))
        ranked, optimal_hist, intercepts = defaultdict(list), Counter(), {}
        rank_laws = defaultdict(Counter)
        seen_phases = set()
        for p, (odd, numerator) in rows.items():
            bits = format(p, f"0{length}b")
            ref = m - k + 1
            signs = [1 if bits[i] == bits[e[ref]] else -1 for i in e[ref:]]
            label = "".join("1" if s > 0 else "0" for s in signs[1:])
            value, opt = cell_peak(e, p, length)
            constant = sum((F(s, (2 * D)**(j + 1))
                            for j, s in enumerate(signs[:-1])), F(0))
            predicted = (1 - constant) / (D + F(signs[-1] > 0, (2 * D)**k))
            insist(1 - 2 * value == predicted, ("cell", gaps, p, label))
            interior = all(p < t * scale < p + 1 for t in opt)
            insist(len(opt) == 1 and interior == (signs[-1] > 0), ("boundary", gaps, p))
            ranked[label].append(value)
            rank_laws[label][odd] += 1
            if value == peak:
                seen_phases |= opt
                optimal_hist[odd] += 1
            # Keep singleton orientations in their original order, then the pair's.
            starts = [bits[i] for i in e]
            key = tuple(starts[:m-k] + starts[m-k+2:] + [starts[m-k]])
            intercepts[key] = numerator
        insist(seen_phases == phases, ("phase sets", gaps))
        target_hist = multiply([(1, d)] * (m - k) + [(d + k, d + 1 + k * d)])
        insist(optimal_hist == target_hist, ("optimal histogram", gaps))
        insist(len(ranked) == 2**k, ("levels", gaps))
        values = []
        for label in sorted(ranked):
            v = ranked[label]
            insist(len(v) == 2**(m-k+1) and min(v) == max(v), ("multiplicity", gaps))
            h = label.count("1")
            target = multiply([(1, d)] * (m - k)
                              + [(d + d*k - (d-1)*h, d + 1 + k + (d-1)*h)])
            insist(rank_laws[label] == target, ("level law", gaps, label))
            values.append(v[0])
        distinct = len({tuple(sorted(f.items())) for f in rank_laws.values()})
        insist(distinct == (1 + (k + 1)//2 if d == 2 else k + 1),
               ("level law count", gaps))
        insist(all(x < y for x, y in zip(values, values[1:])), ("order", gaps))
        mean = F(sum(u for _, u in rows.values()), len(rows) * scale)
        if k:
            expected_rise = delta * F(3**d + 3, 4 * D)**(k - 1)
            insist(mean - prior == expected_rise > 0, ("mean", gaps))
            insist(set(intercepts) == set(old) and len(old) == 2**(m+1), ("keys", gaps))
            for key, value in intercepts.items():
                sign = 1 if key[m-k] == "0" else -1
                insist((value - old[key]) * sign > 0, ("swap", gaps, key))
        old, prior = intercepts, mean
        results.append({"k": k, "gaps": gaps, "loneliness": str(peak),
                        "levels_low_to_high": [str(t) for t in values],
                        "attaining_phases_mod_one": sorted(map(str, phases), key=F),
                        "odd_law": dict(sorted(observed_law.items())),
                        "optimal_cell_odd_law": dict(sorted(optimal_hist.items())),
                        "mean_intercept": str(mean)})
    return results


def main():
    info = {"general": general_cases()}
    cases = [(d, n) for d in range(2, 7) for n in range(2, 7) if n * (d + 1) - 1 <= 17]
    comparison = {(d, n): short_gap_cases(d, n) for d, n in cases}
    info.update({
        "one_short_gap": {
            "families_d_n": cases,
            "schedules": sum(n - 1 for d, n in cases),
            "individual_cells": sum((n - 1) * 2**(n - 1) for d, n in cases),
            "mean_swaps": sum(n - 2 for d, n in cases),
            "paired_swaps": sum((n - 2) * 2**(n - 1) for d, n in cases)},
        "example_d2_n5": comparison[2, 5],
        "result": "all exact checks passed"})
    print(json.dumps(info, indent=2))


if __name__ == "__main__":
    main()
