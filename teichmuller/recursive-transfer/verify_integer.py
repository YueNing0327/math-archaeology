"""Independent integer cycle-decomposition check of exception.md (1).

Run with Python 3.9+, standard library only. Inputs are multisets of three
unit simple cycles, not necessarily distinct flow tables. Enumerate every
multiset on 4 and 5 vertices; sample on 6 and 7. The search may decompose
the table into ANY number of unit cycles. This finite test is not a proof
for arbitrary real flows.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from random import Random


def simple_cycles(n):
    """List each orientation once, starting at its smallest vertex."""
    for length in range(2, n + 1):
        for subset in combinations(range(n), length):
            for tail in permutations(subset[1:]):
                yield (subset[0],) + tail


def cycle_edges(n, cycle):
    return tuple(n * i + j for i, j in zip(cycle, cycle[1:] + cycle[:1]))


def integer_solver(n, cycles):
    """Compute one minimum per excluded vertex, without using the formula."""
    containing = [[] for _ in range(n * n)]
    for cycle in cycles:
        edges = cycle_edges(n, cycle)
        cost = tuple(int(len(cycle) == n - 1 and k not in cycle) for k in range(n))
        for edge in edges:
            containing[edge].append((edges, cost))

    @lru_cache(maxsize=None)
    def minimum(flow):
        if not any(flow):
            return (0,) * n
        # Every decomposition must use this edge in at least one unit cycle.
        first = next(i for i, amount in enumerate(flow) if amount)
        best = None
        for edges, cost in containing[first]:
            if not all(flow[edge] for edge in edges):
                continue
            residual = list(flow)
            for edge in edges:
                residual[edge] -= 1
            tail = minimum(tuple(residual))
            candidate = tuple(a + b for a, b in zip(cost, tail))
            # Each k is a separate optimization, not one simultaneous minimum.
            best = candidate if best is None else tuple(map(min, best, candidate))
            if not any(best):
                break
        if best is None:
            raise ArithmeticError(f"no unit cycle covers edge {first}: {flow}")
        return best

    return minimum


def canonical(cycle):
    start = cycle.index(min(cycle))
    return cycle[start:] + cycle[:start]


def permutation_terms(n, k):
    """Compile the closing edge and all subtractions of L_k for each order."""
    for order in permutations(i for i in range(n) if i != k):
        jumps = tuple(n * i + j for pos, i in enumerate(order) for j in order[pos + 2:])
        departures = tuple(n * k + j for j in order[1:])
        yield n * order[-1] + order[0], jumps + departures, canonical(order)


def check_table(n, triple, minimum, terms):
    amounts = [0] * (n * n)
    for cycle in triple:
        for edge in cycle_edges(n, cycle):
            amounts[edge] += 1
    flow = tuple(amounts)
    actual = minimum(flow)
    exceptional = {}
    for k, rows in enumerate(terms):
        predicted = 0
        for closing, deductions, orientation in rows:
            if not flow[closing]:
                continue
            score = flow[closing] - sum(flow[edge] for edge in deductions)
            if score > 0:
                if exceptional.setdefault(k, orientation) != orientation:
                    raise ArithmeticError(f"two positive orientations: {triple}, k={k}")
                if triple.count(orientation) < score:
                    raise ArithmeticError(f"missing forced cycle: {triple}, k={k}")
                predicted = max(predicted, score)
        if actual[k] != predicted:
            raise ArithmeticError(f"{triple}, k={k}: integer {actual[k]}, formula {predicted}")
    if len(exceptional) > 2:
        raise ArithmeticError(f"too many exceptional vertices: {triple}, {exceptional}")
    if len(exceptional) == 2:
        k, other = exceptional
        replaced = tuple(k if i == other else i for i in exceptional[k])
        if canonical(replaced) != exceptional[other]:
            raise ArithmeticError(f"incompatible forced cycles: {triple}, {exceptional}")
    return len(exceptional)


def main():
    random = Random(621)
    total = 0
    for n, count in ((4, 1540), (5, 102340), (6, 1200), (7, 350)):
        cycles = tuple(simple_cycles(n))
        minimum = integer_solver(n, cycles)
        terms = tuple(tuple(permutation_terms(n, k)) for k in range(n))
        if n <= 5:
            triples = combinations_with_replacement(cycles, 3)
        else:
            triples = (random.choices(cycles, k=3) for _ in range(count))
        histogram = [0, 0, 0]
        for triple in triples:
            histogram[check_table(n, triple, minimum, terms)] += 1
        minimum.cache_clear()
        if sum(histogram) != count:
            raise ArithmeticError(f"wrong number of triples for n={n}: {histogram}")
        total += count
        mode = "exhaustive" if n <= 5 else "sampled"
        print(f"n={n}: {count} {mode} triples; 0/1/2 exceptional vertices: {histogram}")
    print(f"PASS: all {total} triples, every excluded vertex.")


if __name__ == "__main__":
    main()
