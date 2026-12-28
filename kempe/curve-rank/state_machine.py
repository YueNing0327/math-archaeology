"""Compile a finite transition relation into a static polynomial.

Python 3.11+, standard library. See state-machine.md. The simulation uses
minimum total variation of the scalar readings, not a table lookup.
The emitted integer instance is for the per-letter budget theorem.
"""
import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

if __package__:
    from .ports import Ports
    from .port_graph import distances, line_graph, verify_stations
else:
    from ports import Ports
    from port_graph import distances, line_graph, verify_stations


ABA = {
    "states": ["empty", "A", "AB", "lit"],
    "alphabet": ["A", "B"],
    "initial": "empty",
    "accepting": ["lit"],
    "transitions": [
        ["empty", "A", "A"], ["empty", "B", "empty"],
        ["A", "A", "A"], ["A", "B", "AB"],
        ["AB", "A", "lit"], ["AB", "B", "empty"],
        ["lit", "A", "lit"], ["lit", "B", "lit"],
    ],
}


class Machine:
    def __init__(self, table, decoys=False):
        if not isinstance(table, dict):
            raise ValueError("Machine must be an object.")
        self.table = table
        self.states = tuple(table["states"])
        self.alphabet = tuple(table["alphabet"])
        for labels in (self.states, self.alphabet):
            if not labels or not all(isinstance(x, str) and x for x in labels):
                raise ValueError("Use nonempty string labels.")
            if len(labels) != len(set(labels)):
                raise ValueError("State and symbol lists cannot contain duplicates.")
        if any(len(x) != 1 for x in self.alphabet):
            raise ValueError("Use single-character symbols.")
        self.n = len(self.states)
        self.b = len(self.alphabet)+1
        self.initial = self.states.index(table["initial"])
        self.accepting = {self.states.index(x) for x in table["accepting"]}
        self.arcs = [(self.states.index(s), 1+self.alphabet.index(a), self.states.index(t))
                     for s, a, t in table["transitions"]]
        if len({(s, a) for s, a, _ in self.arcs}) != self.n*len(self.alphabet):
            raise ValueError("Each state needs a successor for every input.")
        self.edges = [(s, s, 0) for s in range(self.n)]
        for i, (s, a, t) in enumerate(self.arcs):
            mid = self.n+i
            left, right = self.n+2*i, self.n+2*i+1
            self.edges.extend([(s, left, a), (mid, left, -a),
                               (mid, right, self.b), (t, right, -self.b)])
        self.rows, self.cols = self.n+len(self.arcs), self.n+2*len(self.arcs)
        if decoys:
            for s in range(self.n):
                self.edges.extend([(s, self.cols, self.b+1), (s, self.cols+1, -self.b-1)])
                self.cols += 2
        self.graph = line_graph(self.edges)
        self.height = [z for _, _, z in self.edges]
        self.cache = {}

    def pulse(self, a):
        return [0, a, -a, self.b, -self.b, 0]

    def costs(self, source, a, backwards=False):
        key = (source, a, backwards)
        if key not in self.cache:
            prices = {source: 0}
            values = self.pulse(a)
            for wanted in (values[::-1] if backwards else values)[1:]:
                best = distances(self.graph, prices)
                prices = {i: best[i] for i, z in enumerate(self.height) if z == wanted}
            self.cache[key] = tuple(prices[i] for i in range(self.n))
        return self.cache[key]


    def advance(self, states, symbol, backwards=False):
        a = self.alphabet.index(symbol)+1
        return {t for s in states for t, cost in enumerate(self.costs(s, a, backwards))
                if cost <= 4*(a+self.b)+1}

    def verify(self):
        checks = 0
        for s in range(self.n):
            for a in range(1, self.b):
                for reverse in (False, True):
                    true = {v for start, letter, stop in self.arcs
                            for u, v in [(stop, start) if reverse else (start, stop)]
                            if letter == a and u == s}
                    baseline = 4*(a+self.b)
                    for t, cost in enumerate(self.costs(s, a, reverse)):
                        if t in true:
                            assert cost == baseline
                        else:
                            assert cost >= baseline+2
                        checks += 1
        return checks

    def model(self):
        return Ports(self.rows, self.cols, self.edges, self.b+2)

    def emit(self, horizon=1):
        if type(horizon) is not int or horizon < 1:
            raise ValueError("Horizon must be a positive integer.")
        model = self.model()
        H = max(model.H_min, 100*model.bound, 8*self.b+3, 10*horizon*model.bound)
        root_sum, reference = verify_stations(model)
        gain = 4*model.d**2*model.T**2+4*(self.b+2)+4
        data = model.export(H)
        data.update({
            "machine": self.table,
            "horizon_for_global_minimum": horizon,
            "per_letter_budget_horizon": "unbounded",
            "terminal_ids": {s: i+1 for i, s in enumerate(self.states)},
            "channel_ids_XYZW": [list(range(self.n+4*i+1, self.n+4*i+5))
                                 for i in range(len(self.arcs))],
            "ports_x_y_height": self.edges,
            "sensor": {
                "input": "A is the final matrix, zero-based indices",
                "root_sum": "-2*A[0,2]/(M*H**(2*d-2))",
                "second": "2*A[0,3]/(M*H**(2*d-3))",
                "readout": "second-E0+C*(root_sum-S0)",
                "S0": str(root_sum), "E0": str(reference), "C": str(gain),
            },
            "instructions": {
                letter: {"at_rank_two": self.pulse(a), "budget_in_units": 4*(a+self.b)+1}
                for a, letter in enumerate(self.alphabet, 1)
            },
        })
        return data


def verify_examples():
    checks = 0
    # All complete two-state, two-letter relations; successors can be either
    # singleton or both destinations. Check unconstrained intermediate walks.
    for masks in product((1, 2, 3), repeat=4):
        table = {"states": ["0", "1"], "alphabet": ["A", "B"], "initial": "0",
                 "accepting": ["1"], "transitions": [
                     [str(i//2), "AB"[i % 2], str(t)] for i, mask in enumerate(masks)
                     for t in range(2) if (1 << t) & mask]}
        for decoys in [False, True]:
            checks += Machine(table, decoys).verify()
    example = Machine(ABA)
    checks += example.verify()
    verify_stations(example.model())
    tested = 0
    for size in range(11):
        for word in product("AB", repeat=size):
            states = {example.initial}
            for symbol in word:
                states = example.advance(states, symbol)
            assert len(states) == 1
            assert bool(states & example.accepting) == ("ABA" in "".join(word))
            tested += 1
    print(f"Forward and reversed cost checks: {checks}. ABA words: {tested}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--machine", type=Path, help="A complete table in the ABA format")
    parser.add_argument("--word", help="Use a string of single-character input symbols")
    parser.add_argument("--horizon", type=int, default=1,
                        help="Guarantee global correctness through this word length")
    parser.add_argument("--json", action="store_true", help="Emit the factorized target and sensor")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O.")
    try:
        table = json.loads(args.machine.read_text("utf-8-sig")) if args.machine else ABA
        machine = Machine(table)
        word = args.word if args.word is not None else ("" if args.machine else "BAABA")
        if not set(word) <= set(machine.alphabet):
            raise ValueError("Unknown input symbol.")
        if args.horizon < 1:
            raise ValueError("Horizon must be a positive integer.")
        if args.json:
            print(json.dumps(machine.emit(args.horizon), ensure_ascii=True, indent=2))
            return
    except (OSError, TypeError, ValueError, KeyError) as error:
        parser.error(str(error))
    verify_examples()
    machine.verify()
    model = machine.model()
    verify_stations(model)
    print(f"States={machine.n}, arcs={len(machine.arcs)}, ports={model.m}, degree={2*model.d}.")
    states = {machine.initial}
    print("Initial:", machine.states[machine.initial])
    for symbol in word:
        states = machine.advance(states, symbol)
        a = machine.alphabet.index(symbol)+1
        labels = ", ".join(machine.states[s] for s in sorted(states))
        print(f"{symbol}: {machine.pulse(a)}, budget {4*(a+machine.b)+1} -> {labels}")
    print("Accepted" if states & machine.accepting else "Rejected")


if __name__ == "__main__":
    main()
