"""Exact extended-double-shuffle reduction through weight 10.

Run python -B verify_ring_edge_shuffle.py [--all]. Standard library only.
No numerical comparison or independence assumption. See ring-edge-shuffle.md.
The primary row set uses convergent double shuffles and a single initial 1.
We then check *all* relations of Ihara-Kaneko-Zagier (3.4), duality and
compatibility with multiplication on the entire finite quotient.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd
import generate_ring_edge_zeta as edge
import generate_ring_edge_powers as phases


def require(condition, details):
    if not condition:
        raise ArithmeticError(details)


def encode(word):
    return "".join("0"*(s-1)+"1" for s in word)


def decode(binary):
    require(binary.endswith("1") or binary == "", binary)
    return tuple(1+len(run) for run in binary.split("1")[:-1])


@lru_cache(None)
def words(n, regular=False):
    if regular:
        return tuple(decode("".join(middle)+"1")
                     for middle in product("01", repeat=n-1))
    return tuple(decode("0"+"".join(middle)+"1")
                 for middle in product("01", repeat=n-2))


@lru_cache(None)
def shuffle(x, y):
    if not x or not y:
        return ((x or y, 1),)
    counts = Counter()
    for head, tail, other in ((x[0], x[1:], y), (y[0], y[1:], x)):
        for rest, count in shuffle(tail, other):
            counts[head+rest] += count
    return tuple(counts.items())


@lru_cache(None)
def regularized(binary):
    n = len(binary)-len(binary.lstrip("1"))
    if not n:
        return ((decode(binary), 1),)
    if n == len(binary):
        return ()
    return tuple((decode("0"+tail), (-1)**n*count)
                 for tail, count in shuffle("1"*n, binary[n+1:]))


@lru_cache(None)
def strict(u, v):
    """Independent stuffle via a lattice of prefixes, not generator recursion."""
    grid = {(0, 0): Counter({(): 1})}
    for i in range(len(u)+1):
        for j in range(len(v)+1):
            if not (i or j):
                continue
            row = Counter()
            for di, dj in ((1, 0), (0, 1), (1, 1)):
                if i < di or j < dj:
                    continue
                last = (u[i-1] if di else 0)+(v[j-1] if dj else 0)
                for w, c in grid[i-di, j-dj].items():
                    row[w+(last,)] += c
            grid[i, j] = row
    answer = grid[len(u), len(v)]
    require(dict(answer) == dict(edge.stuffle(u, v)), ("product", u, v))
    return answer


def double_shuffle(u, v):
    # IKZ (3.4) and the constant term of their shuffle regularization.

    counts = Counter(dict(shuffle(encode(u), encode(v))))
    for word, multiplicity in strict(u, v).items():
        counts[encode(word)] -= multiplicity
    result = Counter()
    for binary, coefficient in counts.items():
        if coefficient:
            for word, factor in regularized(binary):
                result[word] += coefficient*factor
    return {word: c for word, c in result.items() if c}


def relations(n, extended=False):
    for k in range(1, n-1):
        for u in words(k, True):
            if u[0] == 1 and k > 1 and not extended:
                continue
            for v in words(n-k):
                if u[0] >= 2 and u > v:
                    continue
                yield double_shuffle(u, v)


def ordinary(n, first=2):
    if n == 0:
        yield ()
    for k in range(first, n+1):
        if k == 2 or k%2:
            for rest in ordinary(n-k, k):
                yield ((k,),)+rest


def labels(n):
    rows = list(ordinary(n))
    if n == 8:
        rows.append(((5, 3),))
    if n == 10:
        rows.extend([((2,), (5, 3)), ((7, 3),)])
    return rows


def expression(label):
    row = {(): 1}
    for word in label:
        updated = Counter()
        for u, c in row.items():
            for v, d in strict(u, word).items():
                updated[v] += c*d
        row = updated
    return row


def insert(pivots, row):
    # Sparse, fraction-free row reduction.
    while row:
        p = min(row)
        if p not in pivots:
            pivots[p] = row
            return True
        old = pivots[p]
        a, b = old[p], row[p]
        g = gcd(a, b)
        a //= g
        b //= g
        row = {i: a*c for i, c in row.items()}
        for i, c in old.items():
            row[i] = row.get(i, 0)-b*c
        d = gcd(*row.values())
        row = {i: c//d for i, c in row.items() if c}
    return False


def build(n):
    # Solve for every word in the chosen coordinates, using the short rows.
    order = sorted(words(n), key=lambda w: (-len(w), w))
    index = {w:i for i,w in enumerate(order)}
    count = len(index)
    rows = sorted(relations(n), key=len)
    pivots = {}
    for row in rows:
        insert(pivots, {index[w]: c for w, c in row.items()})
    require(len(pivots)+len(labels(n)) == count, ("ordinary rank", n, len(pivots)))
    for j, label in enumerate(labels(n)):
        row = {index[w]: c for w, c in expression(label).items()}
        row[count+j] = -1
        require(insert(pivots, row) and max(pivots) < count, ("labels", n, label))
    require(len(pivots) == count, "square system")
    solved = {}
    for p in range(count-1, -1, -1):
        values = Counter()
        for i, c in pivots[p].items():
            if i == p:
                continue
            terms = solved[order[i]] if i < count else {labels(n)[i-count]: 1}
            for tag, value in terms.items():
                values[tag] -= Q(c,pivots[p][p])*value
        solved[order[p]] = {tag: c for tag, c in values.items() if c}
    return solved, len(rows)


def reduce_row(row, mapping):
    out = Counter()
    for word, c in row.items():
        for label, factor in mapping[word].items():
            out[label] += c*factor
    return {k:v for k,v in out.items() if v}


def render(reduced):
    out = []
    for tag, c in sorted(reduced.items(), key=lambda item:(sum(map(sum,item[0])), item[0])):
        term = "*".join("Z("+",".join(map(str, w))+")" for w in tag)
        out.append(str(c)+("*"+term if term else ""))
    return " + ".join(out).replace("+ -","- ") or "0"



# 10 times the weight-8 functional, indexed by 0bbbbbb1 with the six
# middle bits in lexicographic order. This certificate is independent
# of elimination order and can be tested directly on the generated rows.
TEN_WITNESS = (
      0,   0,  -4,   0, 10, -7,   4,  0,
      0,  25, -18,  -6,-10, 15, -12,  0,
    -10, -15, -13,  15, 40,-36,  27, -7,
      0,   0,  18,  25,-15,-15,  -7,  0,
      4,  -7,  40, -12,-27, 27, -54,  4,
    -22,  18,   0, -18, 27,-13,  40, -4,
     10, -15,  27, -10,-54, 40, -27, 10,
     30,   0, -22,   0, 10,-10,   4,  0,
)
FUNCTIONAL = dict(zip(words(8), TEN_WITNESS))


def witness(row):
    return sum((c*FUNCTIONAL.get(word, 0) for word, c in row.items()), Q(0))/10


def products(left, right):
    out = Counter()
    for u, x in left.items():
        for v, y in right.items():
            for word, c in strict(u, v).items():
                out[word] += x*y*c
    return out


def dual(word):
    return decode(encode(word)[::-1].translate(str.maketrans("01", "10")))


def verify(n, mapping):
    num = 0
    for relation in relations(n, True):
        require(not reduce_row(relation, mapping), ("extended relation", n, relation))
        if n == 8:
            require(witness(relation) == 0, "extended witness")
        num += 1
    for word in words(n):
        require(mapping[word] == mapping[dual(word)], ("duality", word))
        if n == 8:
            require(mapping[word].get(((5, 3),), 0) == witness({word: 1}), word)
    for label in labels(n):
        require(reduce_row(expression(label), mapping) == {label: 1}, ("basis", label))

    # Show that multiplying by arbitrary lower-weight words respects
    # the quotient, even for products of relations inherited from below.
    for k in range(2, n//2+1):
        table = {}
        for u, v in product(labels(k), labels(n-k)):
            table[u, v] = reduce_row(products(expression(u), expression(v)), mapping)
        for u, v in product(words(k), words(n-k)):
            row = strict(u, v)
            if n == 8:
                require(witness(row) == 0, ("product witness", u, v))
            expected = Counter()
            for a, x in mapping[u].items():
                for b, y in mapping[v].items():
                    for tag, c in table[a, b].items():
                        expected[tag] += x*y*c
            require(Counter(reduce_row(row, mapping)) == expected, ("algebra", u, v))
    return num


def inputs():
    first = edge.generate(9)
    edge.self_check(first, count=10)
    a, b = phases.generate(10)
    return [("C", first), ("a", a), ("b", b)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="print every reduced coefficient")
    args = parser.parse_args()
    values = {(): {(): Q(1)}}
    print("weight  words  short  all_EDS  rank  coordinates")
    for n in range(2, 11):
        solved, short = build(n)
        values.update(solved)
        full = verify(n, values)
        print(f"{n:6} {len(solved):6} {short:6} {full:8} "
              f"{len(solved)-len(labels(n)):5} {len(labels(n)):6}")
    require(len(FUNCTIONAL) == 64 and witness({(8,): 1}) == 0
            and witness({(5, 3): 1}) == 1, "witness normalization")
    for name, rows in inputs():
        first, coefficient, final = {
            "C": (7, Q(-15921, 512), Q(-27396175, 32768)),
            "a": (8, Q(-79970, 2187), Q(-1686910535, 2204496)),
            "b": (8, Q(1041269, 6561), Q(7828983775, 2204496)),
        }[name]
        for k, row in enumerate(rows):
            reduced = reduce_row(row, values)
            special = {tag: c for tag, c in reduced.items() if any(len(v)>1 for v in tag)}
            require(witness(row) == reduced.get(((5, 3),), 0), ("dual", name, k))
            if k < first or k == first+1:
                require(not special, ("ordinary", name, k))
            elif k == first:
                require(special == {((5, 3),): coefficient}, ("first", name, k))
            elif k == first+2:
                require(special[((7, 3),)] == final, ("weight 10", name, k))
            if args.all or special:
                print(f"{name}[{k}] = {render(reduced if args.all else special)}"
                      + ("" if args.all else "  (mod ordinary products)"))
    print("PASS: formal reductions only, not numerical independence.")


if __name__ == "__main__":
    main()
