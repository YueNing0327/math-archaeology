"""Rigorous finite checks for the range examples; Python 3.10+, no external modules."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_threshold import positive_log_bounds, outward, threshold, show, require


def endpoint_rates(ratio):
    r = Q(ratio)
    require(1 < r <= 16)
    low, high = outward(*positive_log_bounds(r))
    b0, b1 = low/(r-1), high/(r-1)
    a0, a1 = r*b0, r*b1
    require(0 < b0 < b1 < 1 < a0 < a1)

    def rate(x):
        return 2*x/(1+x)**2

    left = outward(rate(a1), rate(a0))
    right = outward(rate(b0), rate(b1))
    require(0 < right[0] <= right[1] < left[0] <= left[1] < Q(1,2))
    return left, right


def scale(pair, multiplier):
    require(multiplier > 0)
    return tuple(v*multiplier for v in pair)


def sweep():
    for r in map(Q, [2,"2.002",4,9,16]):
        left, right = endpoint_rates(r)
        common = threshold(r)
        require(0 < right[1] < common[0] < common[1] < 2*right[0])
        for label, pair in (("C",common),("Q(left)/2",left),("Q(right)/2",right)):
            show(f"R={r} {label}",*pair)
            require(pair[1]-pair[0] < Q(1,10**17))
    require(threshold(Q("2.002"))[1] < threshold(2)[0])
    # Translation of a fixed-ratio interval for the continuous envelope d(x)=1/x.
    left4, _ = endpoint_rates(4)
    low = scale(left4,2*Q("1.05"))
    high = scale(left4,2*Q("1.10"))
    show("W(1.05,4.2)", *low)
    show("W(1.10,4.4)", *high)
    require(low[1] < 1 < high[0] and Q(10,11) > threshold(4)[1])

    # h=H_d(2-x); moving the left endpoint only.
    left2, right2 = endpoint_rates(2)
    require(right2[1] < Q(".485") < left2[0])
    for l in map(Q, [".999",1,"1.001"]):
        _, w = endpoint_rates(2/l)
        show(f"right rate for l={l}", *w)
        if l < 1:
            require(w[1] < right2[0])
        elif l > 1:
            require(w[0] > right2[1])
        else:
            require(w == right2)

    h_width = scale(right2,Q(4,3))
    g_width = scale(h_width,2)
    require(h_width[1] < 1 < g_width[0])
    show("max width H, d=3/4", *h_width)
    show("max width G, d=3/4", *g_width)
    require(Q(3,4)<threshold(2)[0])
    print("Mirror rate .485: left yes, right no; H no, G yes at width 1.")


def derivative_signs():
    # Work in the formal variable u=nd(x-r). H=1/(1-u); G=(1+u)/(1+u^2).
    # Independently check the denominator recurrences and the claimed sign formula.
    h = []
    g = []
    for k in range(257):
        h.append(int(k==0)+(h[k-1] if k else 0))
        g.append(int(k in (0,1))-(g[k-2] if k>=2 else 0))
        require(g[k] == (-1)**(k//2) and abs(g[k]) == h[k] == 1)
    print("Formal coefficient signs, k=0..15:", "".join("+" if x>0 else "-" for x in g[:16]))
    print("Checked 257 pairs of endpoint factors; the proof for every k is algebraic.")


if __name__ == "__main__":
    sweep()
    derivative_signs()
