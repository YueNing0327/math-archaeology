"""Compare the two readout thresholds on the same weight-32 bracket trees."""
from functools import cache
from itertools import combinations
from verify_ring_gap_star import make_evaluator, depth
from verify_ring_ladder_four import response, polynomial, comm, sub, pair


E = "E"
A, B = (E, "F"), (E, "G")
X, Y = (E, A), (E, B)
left, right = ((X, Y), A), (E, (X, (A, B)))
control = (E, (E, (A, (A, B))))


def check(value, expected):
    if value != expected:
        raise ArithmeticError((value, expected))


def on_coordinates(points):
    y = tuple((s, 0) for s in points)
    f = make_evaluator({x: ((2*i, 1),) for i, x in enumerate("EFG", 1)}, 0)
    return f(left, y)[0]-f(right, y)[0], f(control, y)[0]


def on_lines(slopes):
    denominator = polynomial(tuple(-s for s in slopes))
    letters = {name: response([1], denominator, w) for name, w in zip("EFG", (3, 5, 7))}

    @cache
    def ev(word):
        if isinstance(word, str):
            return letters[word]
        return comm(ev(word[0]), ev(word[1]))

    old = sub(ev(left), ev(right))
    check(old, pair(ev(E), ev(A), ev(B)))
    return old[0][-1], ev(control)[0][-1]


if __name__ == "__main__":
    for word in (left, right, control):
        check(depth(word), 8)
    # Spot checks only; the universal support bound follows from three leaves.
    for indices in combinations(range(9), 3):
        check(on_coordinates([i+1 if i in indices else 0 for i in range(9)]), (0, 0))
    sample = on_coordinates((1, 3, 4, 5, 0, 0, 0, 0, 0))
    check(sample, (266499072000, -752467968000))
    check(on_lines((1, 2)), (0, 0))
    triple = on_lines((1, 1, 2))
    check(triple, (0, 90114816))
    four = on_lines((1, 1, 1, 2))[0]
    check(four, -90001294700)
    print("PASS: four positions", sample, "three lines", triple, "old four lines", four)
