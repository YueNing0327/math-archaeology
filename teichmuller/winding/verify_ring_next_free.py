"""Exact comparisons for ring-next-free.md. All arithmetic uses integers and fractions."""
from functools import cache
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
from itertools import product


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def simplex(total, size):
    if size == 1:
        yield (total,)
        return
    for left in range(total+1):
        for tail in simplex(total-left, size-1):
            yield (left,)+tail


def valuation(number):
    def exponent(n):
        return (n & -n).bit_length()-1
    return exponent(number.numerator)-exponent(number.denominator) if number else 10**6


def mod2(number):
    require(number.denominator % 2, ('not integral', number))
    return number.numerator % 2


def hoffman(powers):
    return '100'.join('10'*n for n in powers)


@cache
def cut(m, word):
    """Brown normalized deletion, defined only on one-defect subwords."""
    scale = Q(4**m, 2*m*(4**m-1))
    if word == '0'+'10'*m:
        return scale
    position = word.index('100')
    a = position//2
    require(word == '10'*a + '100' + '10'*(m-1-a), ('cut type', word))
    return scale*comb(2*m, 2*a+2)-Q(comb(2*m, 2*a+1), 2*m)


@cache
def read_word(letters, bits):
    """Iterated cuts on literal 0/1 strings, not block polynomials."""
    if not letters:
        return Q(1) if not bits else Q(0)
    m, *remaining = letters
    extended = '0'+bits+'1'
    total = Q(0)
    for start in range(len(bits)-2*m):
        end = start+2*m+2
        portion = extended[start:end+1]
        if portion[0] == portion[-1] or sum(a == b for a, b in zip(portion, portion[1:])) != 1:
            continue
        sign = 1 if portion[0] == '0' else -1
        coefficient = sign*cut(m, portion[1:-1][::sign])
        outside = bits[:start]+bits[end-1:]
        total += coefficient*read_word(tuple(remaining), outside)
    return total


@cache
def lie_word(letters):
    if len(letters) == 1:
        return {letters: 1}
    head, rest = letters[:1], letters[1:]
    out = defaultdict(int)
    for word, value in lie_word(rest).items():
        out[head+word] += value
        out[word+head] -= value
    return {word: value for word, value in out.items() if value}


def read_hoffman(letters, positions):
    return sum((c*read_word(order, hoffman(positions)) for order, c in lie_word(letters).items()), Q(0))


@cache
def block(letters):
    if len(letters) == 1:
        m, = letters
        return {(i, 2*m-i): Q(comb(2*m, i)*(4**m-(i%2)), 2*m*(4**m-1))
                for i in range(2*m+1)}
    n = len(letters)+1
    out = defaultdict(Q)
    for i in range(n):
        j = (i+1) % n
        for dropped, sign in ((j, 1), (i, -1)):
            for previous, coefficient in block(letters[1:]).items():
                base = previous[:dropped]+(0,)+previous[dropped:]
                for (a, b), value in block(letters[:1]).items():
                    key = list(base)
                    key[i] += a
                    key[j] += b
                    out[tuple(key)] += sign*coefficient*value
    return {key: value for key, value in out.items() if value}


def block_read(letters, powers):
    """Full Hoffman extraction including the even subtraction."""
    a, *middle, c = powers
    interior = tuple(2*(b+1) for b in middle)
    poly = block(letters)
    return (poly.get((2*a+1, *interior, 2*c+1), Q(0))
            -poly.get((2*a+2, *interior, 2*c), Q(0)))


def gap_polynomial(letters, odd_chip=False):
    """Expand commutators on independent consecutive differences."""
    out = defaultdict(Q)
    for order, coefficient in lie_word(letters).items():
        # Keilthy bracket extends a left factor on the right; reverse labels.
        factors = []
        for m in reversed(order):
            if odd_chip:
                factors.append([Q(comb(2*m, 2*j+1), 2*m) for j in range(m)])
            else:
                factors.append([Q((-1)**(m-1-j)*comb(m-1, j)) for j in range(m)])
        for powers in product(*(range(len(f)) for f in factors)):
            key = [0]*(len(letters)+1)
            value = Q(coefficient)
            for i, j in enumerate(powers):
                value *= factors[i][j]
                key[i] += j
                key[i+1] += len(factors[i])-1-j
            out[tuple(key)] += value
    return out


def verify_true(letters):
    k = len(letters)
    expected = gap_polynomial(letters)
    total = sum(letters)-k
    for indices in simplex(total, k+1):
        value = block_read(letters, indices)
        require(read_hoffman(letters, indices) == (-1)**k*value, ('binary cut', letters, indices))
        require(mod2(value-expected.get(indices, Q(0))) == 0, ('shadow', letters, indices))
    if k < 2:
        return
    merged = defaultdict(Q)
    for (left, first, *rest), value in expected.items():
        key = [left+first]+rest
        for i in (0, 1):
            idx = list(key)
            idx[i] += 1
            merged[tuple(idx)] += value
    for powers in simplex(total+1, k):
        a, *inside, c = powers
        mid = (0,)+tuple(2*(b+1) for b in inside)
        poly = block(letters)
        collision = (poly.get((2*a+1, *mid, 2*c+1), Q(0))
                     - poly.get((2*a+2, *mid, 2*c), Q(0)))
        require(valuation(collision-2*merged[powers]) >= 2, ('first collision', letters, powers))


def verify_one_gap(k, n):
    letters = (1,)*(k-1)+(n+1,)
    gap = gap_polynomial(letters)
    chip = gap_polynomial(letters, True)
    residual = {key: value-gap.get(key, 0) for key, value in chip.items()}
    # Also include any gaps whose odd-chip coefficient vanishes.
    for key, value in gap.items():
        residual.setdefault(key, -value)
    order = min(valuation(value) for value in residual.values())
    require(order <= 2*n, ('valuation', k, n))
    translated = defaultdict(int)
    count = 0
    for key in simplex(n, k+1):
        count += 1
        actual = (-1)**k*read_hoffman(letters, key)
        require(valuation(actual-chip.get(key, Q(0))) >= order+1, ('nested', k, n, key))
        delta = (actual-gap.get(key, Q(0)))/(2**order)
        if mod2(delta):
            # Specialization (X,Y,...,Y) before and after translating by Y.
            translated[key[0]] ^= 1
            if key[0] == n:
                for j in range(n+1):
                    translated[j] ^= comb(n, j) % 2
    require(any(translated.values()), ('missing obstruction', k, n))
    print(f'one gap k={k}, N={n}: {count} raw words, first failure at 2^{order}')


@cache
def formal(k, n):
    """Full unscaled R, including xy at each vertex."""
    if k == 1:
        return {(2*i+1, 2*(n-i)+1): (-1)**(n-i)*comb(n, i) for i in range(n+1)}
    out = defaultdict(int)
    for key, value in formal(k-1, n).items():
        for i in range(k+1):
            j = (i+1) % (k+1)
            for deleted, sign in ((j, 1), (i, -1)):
                row = list(key)
                row.insert(deleted, 0)
                row[i] += 1
                row[j] += 1
                out[tuple(row)] += sign*value
    return {key: value for key, value in out.items() if value}


def verify_deletion(k, n):
    """Delete each letter literally, with endpoint completion; evaluate at (1,...,1,2)."""
    value = 0
    for powers, coefficient in formal(k, n).items():
        for endpoint, sign in ((0, 1), (k, -1)):
            lengths = [power+1 for power in powers]
            lengths[endpoint] += 1
            bits = []
            initial = 0
            for length in lengths:
                bits.extend(initial ^ (offset % 2) for offset in range(length))
                initial = bits[-1]
            require(bits[0] == 0 and bits[-1] == 1, ('endpoints', powers))
            for index in range(1, len(bits)-1):
                outside = bits[:index]+bits[index+1:]
                repeats = [i for i in range(len(outside)-1) if outside[i] == outside[i+1]]
                if len(repeats) != k-1:
                    continue
                last_length = len(outside)-repeats[-1]-1
                value += coefficient*sign*(-1)**bits[index]*2**last_length
    require(value == 144*3**n*(-4)**(k-2), ('shuffle deletion', k, n, value))
    print(f'shuffle k={k}, N={n}: {len(formal(k,n))} terms, witness={value}')


def main():
    cases = 0
    for k in range(1, 6):
        for n in range(4):
            for indices in simplex(n, k):
                letters = tuple(i+1 for i in indices)
                if lie_word(letters):
                    verify_true(letters)
                    cases += 1
    print('True nested brackets tested:', cases)
    block.cache_clear()
    require([block_read((1, 2), key) for key in simplex(1, 3)]
            == [Q(3, 5), -Q(8, 9), Q(13, 45)], 'genuine N=1 counterexample')
    for k, n in [(2, 2), (2, 3), (3, 4), (3, 6), (4, 4), (4, 7), (5, 8)]:
        verify_one_gap(k, n)
        read_word.cache_clear()
    for k, n in [(2, 2), (3, 4), (4, 4), (5, 8), (6, 16)]:
        verify_deletion(k, n)
    print('PASS: true cuts, mod-2 shadow, first collisions, one-gap and shuffle obstructions')


if __name__ == '__main__':
    main()
