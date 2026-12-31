#!/usr/bin/env python3
"""Minimum mutual information for a list-success target on a finite law.

This module uses no floating point in the optimizer or the realization.
Only the human-readable decimal 'bits' is approximate; 'log2' is exact.
SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from collections.abc import Iterator, Sequence
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import sys

_ZERO, _ONE = Fraction(0), Fraction(1)


def _rational(x: Fraction | int | str) -> Fraction:
    if isinstance(x, Fraction) or type(x) is int:
        return Fraction(x)
    if isinstance(x, str) and re.fullmatch(r"[+-]?(?:[0-9]+/[0-9]+|[0-9]+(?:\.[0-9]*)?|\.[0-9]+)", x.strip()):
        try:
            return Fraction(x.strip())
        except ZeroDivisionError as e:
            raise ValueError("zero denominator") from e
    raise ValueError("use an integer, Fraction or decimal/fraction string; no floats")


def _levels(blocks: list[tuple[int, int]], slots: int, mass: Fraction, top: bool) -> Fraction:
    """Peel whole equal-weight blocks from one end. Ties at the cutoff are clipped."""
    u, v = mass.numerator, mass.denominator
    for weight, multiplicity in blocks if top else reversed(blocks):
        delta = weight * slots * v - u
        if (delta < 0 if top else delta > 0):
            return Fraction(u, slots * v)
        u -= multiplicity * weight * v
        slots -= multiplicity
        if slots <= 0:
            raise ArithmeticError("inconsistent threshold: no active slots left")
    raise ArithmeticError("no active labels")


def _schedule(inclusion: Sequence[Fraction]) -> dict:
    """Sweep [0,1) once. Each fractional label contributes at most two changes."""
    initial = []
    entering, leaving = defaultdict(list), defaultdict(list)
    position = _ZERO
    for i, a in enumerate(inclusion):
        if a == 0:
            continue
        if a == 1:
            initial.append(i)
            continue
        end = (position + a) % 1
        if position == 0 or (position > end > 0):
            initial.append(i)
        if position:
            entering[position].append(i)
        if end:
            leaving[end].append(i)
        position = end
    if position or entering.keys() != leaving.keys():
        raise ArithmeticError("unbalanced sweep")
    return dict(initial=initial, events=[
        dict(at=str(u), leave=leaving[u], enter=entering[u]) for u in sorted(entering)
    ])


def iter_lists(report: dict) -> Iterator[tuple[tuple[int, ...], Fraction]]:
    """Yield each sweep cell's list and exact unconditional mass, in sweep order."""
    schedule = report["schedule"]
    labels = set(schedule["initial"])
    prev = _ZERO
    for event in schedule["events"]:
        at = Fraction(event["at"])
        yield tuple(sorted(labels)), at - prev
        labels.difference_update(event["leave"])
        labels.update(event["enter"])
        prev = at
    yield tuple(sorted(labels)), _ONE - prev


def iter_row(report: dict, i: int) -> Iterator[tuple[tuple[int, ...], Fraction]]:
    """Yield one row P(list | true label index i), with the same cells as iter_lists."""
    if type(i) is not int or not 0 <= i < len(report["counts"]):
        raise ValueError("label index out of range")
    if report["mode"] == "free":
        yield from iter_lists(report)
        return
    low, high = Fraction(report["low"]), Fraction(report["high"])
    divisor = min(high, max(low, Fraction(report["counts"][i])))
    for labels, weight in iter_lists(report):
        yield labels, weight * (high if i in labels else low) / divisor


def _phi(u: Fraction, upper: bool) -> float:
    """Upper: -ln(1-u)-u. Lower: (1-u)*ln(1-u)+u. Avoid cancellation near 0."""
    x = float(u)
    if x < 0.25:
        series = 0.0
        for k in range(34, 1, -1):
            series = series*x + 1/(k if upper else k*(k-1))
        return x*x*series
    if not upper:
        return x + (1-x)*math.log1p(-x) if x < 1.0 else 1.0
    if x < 0.5:
        return -math.log1p(-x) - x
    # Never convert an arbitrarily large ratio into a float.
    ratio = 1 / (1-u)
    n, d = ratio.numerator, ratio.denominator
    e = n.bit_length() - d.bit_length()
    return math.log(n / (d << e)) + e*math.log(2) - x


def _information(blocks, values, low, high, total) -> tuple[list[list[str]], float]:
    # On an active label r, r = a*high + (1-a)*low.
    # Exact certificate: [a*high log high + (1-a)*low log low - r log r] / N.
    expression = defaultdict(Fraction)
    numeric = []
    for r, count in blocks:
        a = values[r]
        if a == 0 or a == 1:
            continue
        unit = Fraction(count, total)
        expression[high] += a * high * unit
        if low:
            expression[low] += (1-a) * low * unit
        expression[Fraction(r)] -= r * unit
        numeric.append(float(unit*a*high) * _phi((high-r)/high, True))
        numeric.append(float(unit*(1-a)*r) * _phi((r-low)/r, False))
    terms = [[str(coef), str(arg)] for arg, coef in sorted(expression.items()) if coef and arg != 1]
    return terms, math.fsum(numeric) / math.log(2)


def _fit(blocks: list[tuple[int, int]], width: int, target: Fraction | int | str):
    """Common solver on distinct positive weights, in decreasing order."""
    if type(width) is not int or width < 1:
        raise ValueError("width must be a positive integer")
    q = _rational(target)
    if not 0 <= q <= 1:
        raise ValueError("target must lie in [0,1]")
    n = sum(c for r, c in blocks)
    N, m = sum(r*c for r, c in blocks), min(width, n)

    best_mass = 0
    needed = m
    for cutoff, num in blocks:
        take = min(needed, num)
        best_mass += take * cutoff
        needed -= take
        if not needed:
            break
    baseline = Fraction(best_mass, N)
    answer = dict(total=N, width=width, used_width=m,
                  target=str(q), baseline=str(baseline), success=str(max(q, baseline)))
    if q <= baseline:
        values = None
        answer.update(mode="free", low=None, high=None, z=None, log2=[], bits=0.0)
    else:
        high = _levels(blocks, m, N*q, top=True)
        low = _levels(blocks, n-m, N*(1-q), top=False)
        if not 0 <= low < high:
            raise ArithmeticError("invalid threshold pair")
        values = {r: (_ZERO if r <= low else _ONE if r >= high else (r-low)/(high-low))
                  for r, _ in blocks}
        if not any(0 < b < 1 for b in values.values()):
            raise ArithmeticError("no active labels above the baseline")
        if sum(values[r]*c for r, c in blocks) != m:
            raise ArithmeticError("incorrect total inclusion")
        if sum(max(high, r)*values[r]*c for r, c in blocks) != N*q:
            raise ArithmeticError("incorrect achieved success")
        terms, bits = _information(blocks, values, low, high, N)
        answer.update(mode="interior" if low else "perfect",
                      low=str(low), high=str(high), z=str(high/low) if low else None,
                      log2=terms, bits=bits)
    return answer, values, cutoff, take


def solve(counts: Sequence[int], width: int, target: Fraction | int | str) -> dict:
    """Return a JSON-ready optimal channel and its dual certificate.

    counts are positive integer multiplicities, indexed from 0. 'target' is a lower
    bound on success in [0,1]; at no cost we may exceed it with a constant list.
    width is positive and is capped by the number of labels. Use strings or Fraction
    for nonintegral targets to avoid silently committing to a rounded value.
    """
    if not isinstance(counts, Sequence) or isinstance(counts, (bytes, bytearray, str)):
        raise ValueError("counts must be an ordered sequence of positive integers")
    counts = list(counts)
    if not counts or any(type(r) is not int or r <= 0 for r in counts):
        raise ValueError("counts must be a nonempty sequence of positive integers")
    blocks = sorted(Counter(counts).items(), reverse=True)
    answer, values, cutoff, take = _fit(blocks, width, target)
    answer = dict(counts=counts, **answer)
    if values is None:
        # Deterministic tie-break: take the earliest indices of the cutoff block.
        a = []
        ties = take
        for r in counts:
            choose = r > cutoff or (r == cutoff and ties > 0)
            if choose and r == cutoff:
                ties -= 1
            a.append(_ONE if choose else _ZERO)
    else:
        a = [values[r] for r in counts]
    answer.update(inclusion=[str(b) for b in a], schedule=_schedule(a))
    return answer


def main() -> None:
    parser = argparse.ArgumentParser(description="Minimum list information on a finite distribution.")
    g = parser.add_mutually_exclusive_group(required=True)
    g.add_argument("--counts", type=int, nargs="+", help="positive multiplicities, labels 0,1,...")
    g.add_argument("--file", type=Path, help="UTF-8 JSON array of positive multiplicities")
    parser.add_argument("--width", type=int, required=True)
    parser.add_argument("--target", required=True, help="required success, e.g. 7/8 or 0.875")
    parser.add_argument("--out", type=Path, help="write new JSON file, never overwrite")
    args = parser.parse_args()
    try:
        counts = args.counts if args.file is None else json.loads(args.file.read_text("utf-8-sig"))
        text = json.dumps(solve(counts, args.width, args.target), allow_nan=False, indent=2) + "\n"
        if args.out is None:
            sys.stdout.write(text)
        else:
            with args.out.open("x", encoding="utf8", newline="\n") as stream:
                stream.write(text)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
