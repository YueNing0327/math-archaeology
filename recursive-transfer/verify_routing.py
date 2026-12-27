from fractions import Fraction as Q
def h(q):
    return Q(9, 10)*(1-q)*(1-(1-q)**10)/q
assert (h(Q(1, 10))+5)**4 > 4**4*40
for j in range(8, 72):
    a, b = Q(j, 144), Q(j+1, 144)
    assert (h(a)+3)**2*b <= 8
