"""Integer transforms for a COMPLETE clipped energy or list-budget curve.

A curve is either a dense array starting at 0 or a list of [x, value] knots.
Interpolate in h² for energy, in m for capacity. The last value persists.
No row, budget or label multiplicity is expanded in this module.
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(x, name, minimum=0):
    require(type(x) is int and x >= minimum, f"{name}: integer >= {minimum} required")
    return x


def runs(data, kind):
    """Validate a whole curve; return (inclusive, exclusive, slope) runs."""
    require(kind in ("energy", "capacity"), "unknown curve kind")
    require(isinstance(data, list) and data, f"{kind}: empty curve")
    points = list(enumerate(data)) if type(data[0]) is int else data
    result = []
    left = base = 0
    previous = None
    for i, point in enumerate(points):
        require(isinstance(point, (tuple, list)) and len(point) == 2,
                f"{kind}[{i}]: expected [x, value]")
        x, value = (natural(v, f"{kind}[{i}]") for v in point)
        if i == 0:
            require(x == value == 0, f"{kind} must start at [0, 0]")
            continue
        require(x > left, f"{kind}[{i}]: abscissas must increase strictly")
        step = (x - left) * (x + left if kind == "energy" else 1)
        slope, rem = divmod(value - base, step)
        require(rem == 0 and slope >= 0 and (previous is None or slope <= previous),
                f"{kind}[{i}]: normalized slopes must be nonnegative, "
                "nonincreasing integers")
        if slope:
            if previous == slope:
                result[-1][1] = x
            else:
                result.append([left, x, slope])
        left, base, previous = x, value, slope
    return result


def energy_from_histogram(histogram, band_energy=None):
    """histogram[n] counts distinct labels of frequency n (> 0)."""
    points = [[0, 0]]
    remaining = sum(histogram.values())
    fixed = 0
    for n, multiplicity in sorted(histogram.items()):
        natural(n, "frequency", 1)
        natural(multiplicity, "multiplicity", 1)
        q = n * n * multiplicity if band_energy is None else band_energy(n, multiplicity)
        require(q == n * n * multiplicity, "spectral band inconsistent")
        fixed += q
        remaining -= q // (n * n)
        points.append([n, fixed + n * n * remaining])
    return points


def capacity_from_layers(layers):
    """Sum (b-a)*min(m,k), first combining rectangles of equal height k."""
    widths = Counter()
    for a, b, height in layers:
        widths[height] += b - a
    points = [[0, 0]]
    slope = sum(widths.values())
    m = hit = 0
    for height, width in sorted(widths.items()):
        hit += (height - m) * slope
        points.append([height, hit])
        m, slope = height, slope - width
    return points


def histogram_from_capacity(data):
    return {n: b - a for a, b, n in runs(data, "capacity")}


def value_at(knots, x, kind="capacity"):
    """Evaluate validated, normalized knots, including the flat tail."""
    natural(x, "query")
    require(kind in ("energy", "capacity"), "unknown curve kind")
    for (a, base), (b, end) in zip(knots, knots[1:]):
        if x <= b:
            power = 2 if kind == "energy" else 1
            return base + (end - base) * (x**power - a**power) // (b**power - a**power)
    return knots[-1][1]


def information(histogram, total):
    """sum n*r*log2(total/n), still unnormalized; caller sets precision."""
    numerator = Decimal(0)
    for n, multiplicity in sorted(histogram.items()):
        if total == n:
            continue
        # Avoid loss for log(1+x) with x so small that 1+x rounds to 1.
        x = Decimal(total - n) / n
        log_ratio = x - x*x/2 if x < Decimal("1e-24") else (1 + x).ln()
        numerator += (n * multiplicity) * log_ratio
    return numerator / Decimal(2).ln()


def bits_text(x):
    return format(x, ".20g") if x else "0"


def fiber(spec):
    """Either direction, with roundtrip verification and optional mass."""
    require(isinstance(spec, dict), "fiber must be an object")
    require(not (set(spec) - {"mass", "energy", "capacity"}), "unknown fiber fields")
    require("energy" in spec or "capacity" in spec, "need energy or capacity")
    supplied = histogram_from_capacity(spec["capacity"]) if "capacity" in spec else None
    energy = spec["energy"] if "energy" in spec else energy_from_histogram(supplied)
    layers = runs(energy, "energy")
    capacity = capacity_from_layers(layers)
    histogram = histogram_from_capacity(capacity)
    require(supplied is None or histogram == supplied, "energy and capacity disagree")
    canonical = energy_from_histogram(histogram)
    require(runs(canonical, "energy") == layers, "inconsistent energy roundtrip")
    total = capacity[-1][1]
    if "mass" in spec:
        require(natural(spec["mass"], "mass") == total, "mass disagrees with curve")
    with localcontext() as context:
        context.prec = 64
        entropy = bits_text(information(histogram, total) / total) if total else None
    return dict(mass=total, labels=capacity[-1][0], energy=canonical,
                layers=layers, capacity=capacity, conditional_bits=entropy,
                histogram=[[n, k] for n, k in sorted(histogram.items())])


def compare_pool(fibers, pooled_capacity, default_slots, budgets=None):
    """Compare fixed quotas against pooling the same total number of slots."""
    quota = {}
    if budgets is not None:
        require(isinstance(budgets, list), "budgets must be a list of {key, slots}")
        for row in budgets:
            require(isinstance(row, dict) and set(row) == {"key", "slots"}
                    and isinstance(row["key"], list) and all(isinstance(k, str) for k in row["key"]),
                    "budgets require a string-array key and integer slots")
            key = tuple(row["key"])
            require(key not in quota, "duplicate budget key")
            quota[key] = natural(row["slots"], "slots")
        require(quota.keys() == {tuple(item["key"]) for item in fibers},
                "budget keys must match exactly")
    by_key = []
    total_slots = separate = 0
    excess_change, used_change = Counter(), Counter()
    for item in fibers:
        slots = quota.get(tuple(item["key"]), default_slots)
        correct = value_at(item["capacity"], slots)
        total_slots += slots
        separate += correct
        by_key.append(dict(key=item["key"], slots=slots, correct=correct))
        for a, b, q in item["layers"]:
            for h, sign in ((a, 1), (b, -1)):
                excess_change[h] += sign * max(q - slots, 0)
                used_change[h] += sign * min(q, slots)

    # Sweep only endpoints. Empty layers still contribute unused quota.
    runs_out = []
    previous = excess = used = gap = checked = 0
    for h in sorted(excess_change):
        if h > previous:
            unused = total_slots - used
            gain = (h - previous) * min(excess, unused)
            runs_out.append([previous, h, excess, unused, gain])
            gap += gain
            checked += (h - previous) * used
        excess += excess_change[h]
        used += used_change[h]
        previous = h
    pooled = value_at(pooled_capacity, total_slots)
    require(used == excess == 0 and checked == separate and pooled == separate + gap,
            "pooling identity mismatch")
    return dict(total_slots=total_slots, separate_correct=separate, pooled_correct=pooled,
                gap=gap, by_key=by_key, layers=runs_out)


def summarize(fibers, hints=1, list_size=1, budgets=None):
    """Independent per-key list budget, NOT a single list on pooled labels."""
    m = natural(hints, "hints", 1) * natural(list_size, "list_size")
    total = sum(item["mass"] for item in fibers)
    pooled = Counter()
    with localcontext() as context:
        context.prec = 64
        loss = Decimal(0)
        for item in fibers:
            counts = dict(item["histogram"])
            pooled.update(counts)
            loss += information(counts, item["mass"])
        bits = bits_text(loss / total) if total else None
    capacity = capacity_from_layers(run for item in fibers for run in item["layers"])
    hit = value_at(capacity, m)
    one = value_at(capacity, 1)
    require(capacity[-1][1] == total, "aggregate mass mismatch")

    def rate(k):
        if not total:
            return None
        frac = Fraction(k, total)
        return f"{frac.numerator}/{frac.denominator}"

    energy = energy_from_histogram(pooled)
    joint = capacity_from_layers(runs(energy, "energy"))
    pool = compare_pool(fibers, joint, m)
    require(pool["separate_correct"] == hit, "uniform quotas disagree")
    result = dict(mass=total, keys=len(fibers), pooled_energy=energy, pooled_capacity=joint,
                  pool=pool, capacity=capacity, full_slots=capacity[-1][0], conditional_bits=bits,
                  single=dict(correct=one, errors=total-one, fraction=rate(one)),
                  query=dict(hints=hints, list_size=list_size, slots=m, correct=hit,
                             errors=total-hit, fraction=rate(hit), full=(hit == total)))
    if budgets is not None:
        result["custom_pool"] = compare_pool(fibers, joint, m, budgets)
    return result


def convert(document, hints=1, list_size=1, budgets=None):
    """Accept one anonymous fiber or a vector with distinct string-tuple keys."""
    require(isinstance(document, dict), "expected JSON object")
    if "fibers" in document:
        require(not (set(document) - {"fibers", "mass"}), "unknown top-level fields")
        data = document["fibers"]
        require(isinstance(data, list) and data, "nonempty fibers array required")
    else:
        data = [dict(document, key=[])]
        require("key" not in document, "single anonymous fiber must not specify key")
    seen = set()
    fibers = []
    for i, item in enumerate(data):
        require(isinstance(item, dict), f"fiber {i} must be an object")
        key = item.get("key")
        require(isinstance(key, list) and all(isinstance(k, str) for k in key),
                f"fiber {i} requires a string-array key")
        require(tuple(key) not in seen, f"duplicate key at fiber {i}")
        seen.add(tuple(key))
        try:
            result = fiber({k: v for k, v in item.items() if k != "key"})
        except ValueError as error:
            raise ValueError(f"fiber {i}: {error}") from error
        fibers.append(dict(key=key, **result))
    summary = summarize(fibers, hints, list_size, budgets)
    if "mass" in document:
        require(natural(document["mass"], "mass") == summary["mass"],
                "total mass disagrees with keyed curves")
    return dict(schema="keyed-curves/1", summary=summary, fibers=fibers)
