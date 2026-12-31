"""Find the first redundant full measurement round for a fixed linear system."""
import argparse
import json
from pathlib import Path
from fractions import Fraction as Q


def matrix(values, width):
    if not isinstance(values, list) or not values or any(
            not isinstance(row, list) or len(row) != width for row in values):
        raise ValueError("expected a nonempty matrix of width %s" % width)
    if any(type(x) not in (int, str) for row in values for x in row):
        raise ValueError("use integers or rational strings")
    return [[Q(x) for x in row] for row in values]


def add_scaled(a, b, factor):
    return [x + factor*y for x,y in zip(a,b)]


def analyze(doc):
    n = len(doc["A"])
    a = matrix(doc["A"], n)
    block = matrix(doc["C"], n)
    # Each echelon row has a coordinate vector in the selected original rows.
    echelon = {}
    selected, gains = [], []
    for t in range(n+1):
        old = len(selected)
        redundant = []
        for sensor, row in enumerate(block):
            rest = row
            combination = [Q(0)] * n
            for p, (unit, coords) in echelon.items():
                scale = rest[p]
                rest = add_scaled(rest, unit, -scale)
                combination = add_scaled(combination, coords, scale)
            pivot = next((p for p,x in enumerate(rest) if x), None)
            if pivot is None:
                redundant.append(list(map(str,combination[:old])))
                continue
            scale = rest[pivot]
            combination[len(selected)] = -1
            echelon[pivot] = ([x/scale for x in rest], [-x/scale for x in combination])
            selected.append([t,sensor])
        gains.append(len(selected)-old)
        if not gains[-1]:
            break
        block = [[sum(x*y for x,y in zip(row,col)) for col in zip(*a)] for row in block]

    # Differences of initial states that no future observation can distinguish.
    blind = []
    for j in range(n):
        if j in echelon:
            continue
        v = [Q(0)]*n
        v[j] = Q(1)
        for p,(unit,_) in reversed(list(echelon.items())):
            v[p] = -sum(x*y for x,y in zip(v,unit))
        blind.append(list(map(str,v)))
    return dict(rounds_needed=t, rank_gain=gains, rank=len(selected),
                selected=selected, next_from_selected=redundant, blind_basis=blind)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(analyze(json.loads(args.input.read_text(encoding="utf-8-sig"),
                                            parse_float=str)),indent=2))
    except (ValueError, KeyError, TypeError, OSError, ZeroDivisionError) as exc:
        parser.error(str(exc))
