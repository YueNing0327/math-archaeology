"""Double endpoint separation at 425 and 430. No external mathematical packages.
Requires PowerShell 7. Use --small for an inexpensive cross-check only.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import argparse
import subprocess

from verify_ring_order_two import conditions, expand
from verify_ring_bridge_poles import bracket
from verify_ring_edge_depth_finite import lifted, readings, require

ROOT = Path(__file__).resolve().parent
BUILD = """$ErrorActionPreference = 'Stop'
Add-Type -Path ./verify_ring_clock_flow.cs,./verify_ring_tower_flow.cs -CompilerOptions '/optimize','/checked+'
"""
EXPECTED = {
    1009: {211: (717,210,320), 214: (884,369,324), 219: (614,5,106),
           425: (858,369,538), 430: (316,277,381)},
    1013: {211: (573,626,136), 214: (521,604,353), 219: (794,488,855),
           425: (609,889,240), 430: (134,975,187)},
}


def coefficients(weight):
    """Row order: i then j then k = level-i-j."""
    if weight in (11,14):
        return [1]
    require(weight in (211,214,219), "seed")
    shift = int(weight == 219)
    coeff = expand(conditions())
    require(len(coeff) == 216, "polynomial")
    level = 25+shift
    return [coeff.get((i,j,level-i-j-shift),0)
            for i in range(level+1) for j in range(level-i+1)]


def array(values):
    return "[int[]]@("+",".join(map(str,values))+")"


def evaluate(weight, p, width, other=0, direction=None):
    """f_X and its external-source variation, or the two rows of f_X' f_Y."""
    if direction is None:
        first = second = "$null"
    else:
        internal = 11 if weight == 3 else weight
        require(other and min(map(len,direction)) >= internal+width+2, "direction length")
        first, second = map(array, direction)
    if weight == 3:
        call = f"[ClockFlow]::BasicE({p},{width},{other},{first},{second})"
    else:
        level = (weight-11)//8
        poly = array(coefficients(weight))
        call = (f"[ClockFlow]::Transport({level},{p},{weight},{poly},"
                f"{width},{other},{first},{second},$true)")
    command = BUILD+"$rows="+call+'\n$rows[0] -join " "\n$rows[1] -join " "'
    result = subprocess.run(["pwsh", "-NoProfile", "-NonInteractive", "-Command", command],
                            cwd=ROOT, check=True, stdout=subprocess.PIPE)
    data = [list(map(int,s.split())) for s in result.stdout.decode("utf-8-sig").splitlines()]
    require(len(data)==2 and all(len(row)==width+2 for row in data), "width")
    require(all(0<=x<p for row in data for x in row), "residues")
    return data


def subtract(x,y,p):
    require(list(map(len,x))==list(map(len,y)), "dimensions")
    return [[(a-b)%p for a,b in zip(v,w)] for v,w in zip(x,y)]


def check(data, w, p, expected):
    tau = 3*pow(2,-1,p) % p
    for variation,row in enumerate(data):
        u,b,z = row[:3]
        m = (w+4*pow(3,-1,p)*variation)%p
        require((4*b+3*u-3*m*(2*z+u))%p==0, ("Euler",w,variation))
        # Symmetry when interchanging the two spatial endpoints of K.
        reverse = [0]*(len(row)-1)
        for i,k in enumerate(row[3:],2):
            y = (-1)**i*k
            for j in range(i,len(reverse)):
                reverse[j] = (reverse[j]+y)%p
                y = y*(m+j)*tau*pow(j+1-i,-1,p)%p
        require(reverse[2:]==row[3:], ("kernel reversal",w,variation))
    (u,b,z),(du,db,dz) = [row[:3] for row in data]
    factor = pow(tau,-w,p)
    obtained = (2*u%p,2*(b+3*u*pow(4,-1,p))*factor%p,
                (dz+du*pow(2,-1,p)-4*u)*factor%p)
    require(obtained == expected, ("readout",w,p,obtained,expected))
    print("PASS:",w,"modulo",p,"kernel through",len(data[0])-2,"readout",obtained,flush=True)


def literal(p):
    def reduce(value):
        v = Q(value)
        return (v.numerator*pow(v.denominator,-1,p))%p

    e,f = lifted(3),lifted(5)
    raw = bracket(e,bracket(e,f,3,5),3,8)
    x = evaluate(11,p,25)
    y = evaluate(3,p,25)
    z = evaluate(14,p,12)
    for w,row,word in ((11,x,raw), (14,z,bracket(raw,e,11,3))):
        check(row,w,p,tuple(reduce(v/18) for v in readings(w,[288*i for i in word])))
    xy = evaluate(11,p,12,3,y)
    yx = evaluate(3,p,12,11,x)
    require(subtract(xy,yx,p)==z, "PBW outer E versus two directional derivatives")
    print("PASS: both routes to weight 14, both variations, all coordinates.",flush=True)


def full(p, jobs):
    expected = EXPECTED[p]
    def first(w):
        value = evaluate(w,p,220 if w==211 else 212)
        check(value,w,p,expected[w])
        return value

    with ThreadPoolExecutor(jobs) as pool:
        vectors = {w:pool.submit(first,w) for w in (214,211,219)}
        def second(w,v):
            pair = evaluate(w,p,1,v,vectors[v].result())
            print("direction", w, "along", v, pair, flush=True)
            return pair
        tasks = {key:pool.submit(second,*key) for key in
                 ((214,211),(219,211),(211,219),(211,214))}
        for w in (214,219):
            result = subtract(tasks[211,w].result(),tasks[w,211].result(),p)
            check(result,211+w,p,expected[211+w])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime",type=int,choices=tuple(EXPECTED),default=1009)
    parser.add_argument("--jobs",type=int,choices=(1,2,3,4),default=3)
    parser.add_argument("--small",action="store_true")
    options = parser.parse_args()
    literal(options.prime)
    if not options.small:
        full(options.prime, options.jobs)
