"""Exact checks for line-selection.md, Python 3.11+, standard library only.

Run python -B verify_line_selection.py. Combinatorial scores are fractions,
not rounded logarithms. These are finite checks of the constant terms, not
a Dirichlet solver or a replacement for the small-hole estimates.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def differences(xs):
    require(all(a < b for a, b in zip(xs, xs[1:])), "strictly ordered nodes")
    return tuple(tuple(Q(x-y) for y in xs) for x in xs)


def derivatives(table):
    return tuple(prod(d for d in row if d) for row in table)


def polynomial_weights(table, deriv, roots):
    """The roots here are zero-based indices, possibly repeated."""
    values = tuple(prod(row[j] for j in roots) for row in table)
    terms = tuple(p*p/d for p, d in zip(values, deriv))
    require(sum(terms) == 1, "Lagrange leading coefficient")
    return tuple(abs(term) for term in terms)


def odd_scores(xs, tau):
    """All leading candidates, with the zero-slope correction of (3)."""
    m = len(xs)//2
    require(len(xs) == 2*m+1 and Q(1,2) < tau < 1, "odd case")
    table = differences(xs)
    deriv = derivatives(table)
    out = []
    for roots in combinations_with_replacement(range(2*m+1), m):
        h = [roots.count(i) for i in range(2*m+1)]
        slopes = [1-2*(1-tau)*v for v in h]
        if min(slopes) < 0:
            continue
        weights = polynomial_weights(table, deriv, roots)
        # Independently exponentiate the constants of 2 W_i from the periods.
        raw = [prod(abs(d)**(2*h[j]-1) for j, d in enumerate(row) if d)
               for row in table]
        require(all(weights[i] == raw[i] for i, v in enumerate(h) if v == 0),
                "unrooted node identity")
        base = min([Q(1)]+[r for r, slope in zip(raw, slopes) if slope == 0])
        score = max(weights)/base
        require(score >= Q(1,m+1), "universal lower bound")
        out.append((score, roots))
    return sorted(out)


def verify_derivative_roots():
    for xs in ((-1,0,1), (0,Q(4,3),3,6,8), (-7,-5,-1,0,1,5,7)):
        # A has the even zero-based slots as its roots, so A'/A vanishes
        # at the odd slots. The check uses only rational evaluations.
        for x in xs[1::2]:
            require(sum(1/Q(x-y) for y in xs[::2]) == 0, "critical point")
        m = len(xs)//2
        target = (Q(1,m+1), tuple(range(1,len(xs),2)))
        for tau in (Q(3,5), Q(3,4), Q(9,10)):
            ranked = odd_scores(xs,tau)
            require(ranked[0] == target and ranked[1][0] > target[0],
                    ("derivative equality",xs,tau))
    # At tau=3/4 a double root contributes a zero-slope node. Its deleted
    # weight at the left end is 1/24; at tau=4/5 this correction disappears.
    xs = tuple(range(5))
    key = (0,0)
    lookup = lambda tau: {roots: score for score,roots in odd_scores(xs,tau)}
    require(key not in lookup(Q(2,3)) and lookup(Q(3,4))[key] == 24*lookup(Q(4,5))[key],
            "zero-slope correction and candidate cutoff")
    print("PASS: derivative-root equality, half-integer orientation and zero slopes.")


def verify_large_windings():
    for m in (1,2,3,4,5,8,16,32):
        xs = tuple(-Q(1,4**j) for j in range(2*m-1))+(Q(0),Q(4))
        table = differences(xs)
        deriv = derivatives(table)
        target = (2*m-1,)*m
        next_roots = (2*m-2,)+target[1:]
        weights = polynomial_weights(table,deriv,target)
        other = polynomial_weights(table,deriv,next_roots)
        expected = prod(1/(1-x/4) for x in xs[:-2])
        ratio = (1+Q(1,4**(2*m-1)))**2
        require(max(weights[:-1]) <= Q(3,10) and
                max(weights) == weights[-1] == expected > Q(2,3), "far control")
        require(max(other) == other[-1] == expected*ratio < 3, "runner-up")
        if m<=5:
            ranked = odd_scores(xs,1-Q(1,4*m))
            require(len(ranked)==comb(3*m,m) and
                    ranked[:2] == [(expected,target),(expected*ratio,next_roots)] and
                    ranked[2][0] > ranked[1][0], "all root assignments")
            require(min(score for score,roots in ranked if 2*m in roots)>3,
                    "a root at 4")
            print(f"PASS: {2*m+1} points, {len(ranked)} root multisets, n(0)={1-m}.")
    print("PASS: winner and runner-up formulas through m=32 (selected sizes).")


def u(i):
    return Q(comb(2*i,i),4**i)


def v(i):
    return 1/((2*i+1)*u(i))


def grid_weights(m, roots):
    """Direct integer products on 0,...,2m; omit no zero factors."""
    require(len(roots)==len(set(roots))==m and min(roots)>=0 and max(roots)<=2*m,
            "simple grid roots")
    fs = [factorial(i) for i in range(2*m+1)]
    weights = tuple(Q(prod(x-r for r in roots)**2,fs[x]*fs[2*m-x])
                    for x in range(2*m+1))
    require(sum(weights[::2])-sum(weights[1::2])==1, "grid interpolation")
    return weights


def verify_grid():
    # Numeric factors used in the general proof, with exact inequalities.
    require(Q(44,21)**2*u(9)*u(19)/u(28)<Q(987,1000), "inner even nodes")
    require(Q(23,22)**2*v(8)*v(19)/u(28)<Q(616,1000), "moved odd nodes")
    # exp(8) < 3000 by Taylor and a positive geometric upper tail.
    require(sum(Q(8**i,factorial(i)) for i in range(41))
            + Q(8**41,factorial(41))/(1-Q(8,42)) < 3000, "explicit loose envelope")
    for m in (*range(1,41),50,80,100,200,400):
        roots = list(range(1,2*m,2))
        alt = grid_weights(m,roots)
        require(alt[::2]==tuple(u(i)*u(m-i) for i in range(m+1))
                and max(alt)==u(m), "alternating formula")
        b = [j*(j-m)//(2*m) for j in range(m+1)]
        shifts = [y-x for x,y in zip(b,b[1:])]
        require(set(shifts)<={-1,0,1}, "unit shifts")
        prefix_errors = [2*m*val-j*(j-m) for j,val in enumerate(b)]
        require(max(prefix_errors)-min(prefix_errors)<2*m, "bounded rounding discrepancy")
        rounded = grid_weights(m, [x+s for x,s in zip(roots,shifts)])
        require(max(rounded)*(m+1) < 24000, "rounded polynomial bound")
        if m>=28:
            moved_roots = [16 if x==17 else 2*m-16 if x==2*m-17 else x for x in roots]
            shifted = grid_weights(m,moved_roots)
            d = m-17
            require(shifted[18]==Q(4*d,2*d-1)**2*u(9)*u(m-9) and
                    shifted[17]==Q(2*d+1,2*d)**2*v(8)*v(m-9), "two extremal values")
            require(max(shifted)<max(alt), "nonalternation")
            if m==28:
                require(max(shifted)==Q(309429901548625,2955487255461888)
                        and max(alt)==Q(956086325095055,9007199254740992), "57 points")
                print(f"PASS: 57 points, moved={max(shifted)} < alternating={max(alt)}.")
    print("PASS: exact grid products and rounded-root examples through m=400.")


def even_scores(xs):
    m=len(xs)//2
    require(len(xs)==2*m, "even case")
    table = differences(xs)
    ranked = []
    for plus in combinations(range(1,2*m),m-1):
        word = ''.join('+' if i==0 or i in plus else '-' for i in range(2*m))
        scores = [prod(abs(d) if word[i]!=word[j] else 1/abs(d)
                       for j,d in enumerate(row) if d) for i,row in enumerate(table)]
        criterion = prod(max(v for v,sign in zip(scores,word) if sign==s) for s in "+-")
        ranked.append((criterion,word))
    return sorted(ranked)


def verify_grouping():
    four=even_scores(range(4))
    require(four==[(Q(4,3),"+--+"),(Q(9,4),"+-+-"),(Q(36),"++--")], "four scores")
    six=even_scores((0,1,2,3,15,30))
    require(len(six)==10 and six[:2]==[(Q(1450,7),"++--+-"),(Q(78400,377),"+-+-+-")]
            and six[2][0]>six[1][0], "six scores")
    print("PASS: four- and six-node counterexamples.")
    for r in range(1,6):
        for factor in (16,32):
            eta=Q(1,factor*(2*r)**r)
            xs=tuple(2+j*eta for j in range(2*r))
            ranked=even_scores((0,1)+xs)
            factors=tuple((x-1)/x for x in xs)
            name="+-"+"+"*r+"-"*r
            score=prod(factors[:r])/prod(factors[r:])
            ratio=(factors[r]/factors[r-1])**2
            require(ranked[0]==(score,name) and ranked[1][0]==score*ratio, "half split")
            require(min(value for value,word in ranked if word[1]=='+')>64,
                    "same-sign outer points")
            require(max(value for value,word in ranked if word[1]=='-')<4,
                    "opposite-sign outer points")
        print(f"PASS: r={r}, {len(ranked)} balanced words per geometry, winner={name}.")


def main():
    verify_derivative_roots()
    verify_large_windings()
    verify_grid()
    verify_grouping()
    print("PASS: finite rational checks; general claims use the analytic arguments.")


if __name__ == "__main__":
    main()
