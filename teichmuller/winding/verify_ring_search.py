"""Certified sliding-window search for odd rings; see ring-search.md.

python -B verify_ring_search.py                # every odd k=3..71
python -B verify_ring_search.py 67             # one size
python -B verify_ring_search.py 67 --portable  # independent Python-only pass
python -B verify_ring_search.py --crosscheck   # compare with full lists through 21
python -B verify_ring_search.py --limit 81     # extended table

Uses Python 3.11+ and the adjacent verify_ring.py / verify_winding.py.
If PowerShell 7 is available, the default accelerator builds ring-search.cs
in memory. No package installation, network, generated files or floats.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from shutil import which
from subprocess import run

from verify_ring import UNIT, as_word, costs, defects, necklaces, product_score
from verify_winding import log_bounds, require, show

SCALE = 10**7
PAD = SCALE//1000  # Guarantee a 0.001 gap to every excluded word.
ROOT = Path(__file__).resolve().parent


def single(k):
    m = k//2
    for b in range(m//2+1):
        yield "0"+"01"*(m-2*b)+"0011"*b


def surrogate(word, w):
    """Integer oscillation of the diagonal-corrected potential, minus C."""
    sites = [i for i, c in enumerate(word) if c == "1"]
    f = [sum(w[i-j] for j in sites) for i in range(len(w))]
    a = max(f[i] for i in sites)
    b = min(x for c, x in zip(word, f) if c == "0")
    require(a == max(f) and b == min(f), "extrema on wrong colors")
    return a-b-w[0]


def prepare(k):
    weight, width, chords = costs(k)
    # For d!=0, 0 <= -SCALE*log D_d - w[d] < 2.
    require(UNIT % SCALE == 0 and SCALE*width < UNIT, "rounding")
    w = [x//(UNIT//SCALE) for x in weight]
    w[0] = 2*w[1]-w[2]+SCALE//5
    require(all(w[i-1]+w[(i+1)%k] > 2*w[i] for i in range(1, k)), "convexity")
    # This is a feasible upper bound, not a restriction to the trial family.
    base, seed = min((surrogate(s, w), s) for s in single(k))
    cap = base+2*(k-2)+PAD
    h_upper = Q(sum(abs(x)+width for x in weight[1:]), 2*UNIT)
    return w, cap, seed, chords, h_upper


def portable_projection(v, y, n, scale, span):
    """Form exact integer tests; round pivot choices to nearest instead of truncating."""
    k = len(v)
    rows, upper, lower = [], [], []
    for i in range(n):
        coeff = y[i]
        require(sum(coeff[n:]) == scale, "row mass")
        row = [scale*a for a in v[i]]
        for j in range(n, k):
            row = [a-coeff[j]*b for a, b in zip(row, v[j])]
        tail = row[n:]
        ref = row[-1]
        prefix = [a-ref for a in row[:n]]
        # Preserve the constant separately; the known total weight is k//2.
        rows.append((ref*(k//2), prefix))
        upper.append(sum(max(0, a-ref) for a in tail))
        lower.append(sum(min(0, a-ref) for a in tail))
    limits = []
    for i in range(n):
        row = []
        for j in range(i):
            tv = sum(abs(a-b) for a, b in zip(y[i][n:], y[j][n:]))
            require(tv % 2 == 0, "odd total variation")
            width = span*(scale+tv//2)
            row.append((-width+lower[j]-upper[i], width-lower[i]+upper[j]))
        limits.append(row)
    # Choose the *next* rows by approximate elimination. Rounding is harmless:
    # the above projection certified the full residual, not a zero residual.
    p = n-1
    div = rows[p][1][p]
    require(div > 0, "elimination pivot")
    for i in range(p):
        num = rows[i][1][p]
        for j in range(p, k-1):
            a = scale if j == p else -y[p][j]
            y[i][j] += (2*a*num+div)//(2*div)
        y[i][-1] = scale-sum(y[i][p:-1])
    return rows, limits


def accepts(word, rows, limits):
    ones = [j for j, c in enumerate(word) if c == "1"]
    vals = []
    for i, (a, row) in enumerate(rows):
        x = a+sum(row[t] for t in ones)
        for (lo, hi), previous in zip(limits[i], vals):
            if not lo <= x-previous <= hi:
                return False
        vals.append(x)
    return True


def portable(k, w, cap):
    """Pure Python, different row denominator, rounding and diagonal shift."""
    w = w.copy()
    w[0] += SCALE//10
    scale = 2**23
    v = [[w[i-j] for j in range(k)] for i in range(k)]
    y = [[0]*(k-1)+[scale] for _ in range(k)]
    tests = {n: portable_projection(v, y, n, scale, w[0]+cap)
             for n in range(k-1, 0, -1)}
    old = {""}
    seen = peak = 0
    for n in range(1, k+1):
        new = set()
        for u in old:
            for c in "01":
                s = u+c
                if s[1:] not in old:
                    continue
                if n == k:
                    if s.count("1") == k//2 and surrogate(s, w) <= cap:
                        new.add(s)
                elif accepts(s, *tests[n]):
                    new.add(s)
        old = new
        seen += len(new)
        peak = max(peak, len(new))
    return peak, seen, old


def accelerated(tasks):
    # Fixed code, numeric stdin. Checked overflow or compilation failure
    # aborts verification; no integer wraparound is allowed in the filter.
    cmd = r"""
$ErrorActionPreference = 'Stop'
Add-Type -TypeDefinition (Get-Content -Raw -LiteralPath 'ring-search.cs') -CompilerOptions '/optimize+', '/checked+'
while ($null -ne ($row = [Console]::ReadLine())) { [RingWindowSearch]::Run($row) }
"""
    lines = [" ".join(map(str, [cap]+w)) for w, cap, *_ in tasks.values()]
    proc = run(["pwsh", "-NoProfile", "-NonInteractive", "-Command", cmd],
               cwd=ROOT, input="\n".join(lines)+"\n", capture_output=True, encoding="utf-8")
    require(proc.returncode == 0, proc.stderr or proc.stdout)
    answers = {}
    for line in proc.stdout.splitlines():
        fields = line.split()
        k, peak, seen, count = map(int, fields[:4])
        words = set(fields[4:])
        require(len(words) == count and k not in answers, "accelerator output")
        answers[k] = peak, seen, words
    require(answers.keys() == tasks.keys(), "missing size")
    return answers


def rotations(word):
    return {word[i:]+word[:i] for i in range(len(word))}


def deficit_gaps(word):
    """Place the longest alternating stretch last, breaking ties cyclically."""
    k = len(word)
    sites = [i for i in range(k) if word[i] == word[(i+1)%k]]
    diff = [b-a for a, b in zip(sites, sites[1:]+[sites[0]+k])]
    return min(diff[i:]+diff[:i] for i in range(len(diff)) if diff[i-1] == max(diff))


def physical(k, h, score, gap):
    """Sufficient real-domain threshold, using ring.md (3) and (4)."""
    if k > 81:
        return 8*k if gap > Q(1, 100*k*k) else None
    # d=e^-t < 2^-t, c=1/21 < 4/k, H_k <= h. For 9..67 the
    # champion has negative score, enabling the smaller budget Z=t.
    t, extra = (40, Q(0)) if 9 <= k <= 67 else (50, Q(".3"))
    z = t+extra
    d, c = Q(1, 2**t), Q(1, 21)
    inner = (k-1)*d*d/(2*(c-d*d))
    outer = k*d/(2*(1-d))
    # pi > 3, sum of inverse chords <= (k-1)/c.
    err = 4*z/3*(d/((1-d)*(1-2*d)) +
                 d*d*(k-1)/c/((1-d*d/c)*(1-2*d*d/c)))
    require(outer+h < Q(t, 2) and score.hi+2*inner <= 2*extra, "model budget")
    require(Q(3, 2)*(2*t+log_bounds(c/2).lo) > 2*z and
            Q(5*t, 2)-h > 2*z+err, "higher periods or unbalanced")
    require(2*(err+inner) < gap, "physical separation")
    return t


def certify(k, task, answer):
    weights, cap, seed, chords, h = task
    peak, seen, words = answer
    require(seed in words and all(len(s) == k and set(s) == {"0", "1"} and
            s.count("1") == k//2 and surrogate(s, weights) <= cap for s in words),
            "lost seed or incorrect survivor")
    orbits = set()
    for s in sorted(words):
        orbit = rotations(s)
        require(len(orbit) == k and orbit <= words, "incomplete rotations")
        orbits.add(min(orbit))
    # Exact directed product quotients, independent of the diagonal trick.
    scores = {s: product_score(s, chords) for s in orbits}
    best = min(scores, key=lambda s: scores[s].hi)
    value = scores[best]
    # Outside the survivor list, S > S(seed) + 1/1000.
    outside = scores[min(rotations(seed))].lo+Q(PAD, SCALE)
    floor = min([outside]+[iv.lo for s, iv in scores.items() if s != best])
    gap = floor-value.hi
    require(gap > 0, ("overlapping leaders; no uniqueness claim", k))
    runner = None
    if len(scores) > 1:
        second = min((s for s in scores if s != best), key=lambda s: scores[s].hi)
        other = min([outside]+[iv.lo for s, iv in scores.items() if s not in (best, second)])
        if scores[second].hi < other:
            runner = second, scores[second]-value
    # The family classification is done *after* the global certificate.
    family = {min(rotations(s)) for s in single(k)}
    belongs = best in family
    t = physical(k, h, value, gap)
    threshold = f"t>={t}" if t is not None else "discrete only"
    print(f"k={k} peak={peak} kept={seen} orbits={len(orbits)} "
          f"same_edges={defects(best)} family={belongs} {threshold}")
    print("  best", best, show(value, 18))
    if runner:
        print("  next", runner[0], "gap", show(runner[1], 18))
    elif len(scores) == 1 and k > 3:
        print("  certified gap > 0.001")
    elif k > 3:
        print("  certified gap >", (gap*10**9-1)//1, "* 10^-9")
    if not belongs:
        print("  defect spacings:", *deficit_gaps(best))
    return belongs, gap


def crosscheck(use_accelerator):
    tasks = {k: prepare(k) for k in range(3, 22, 2)}
    fast = accelerated(tasks) if use_accelerator else None
    for k, (w, cap, *_) in tasks.items():
        complete = set()
        count = 0
        for mask in necklaces(k, k//2):
            s = as_word(mask, k)
            count += 1
            if surrogate(s, w) <= cap:
                complete.update(rotations(s))
        require(k*count == comb(k, k//2), "incomplete reference count")
        require(portable(k, w, cap)[2] == complete, ("Python mismatch", k))
        if fast is not None:
            require(fast[k][2] == complete, ("C# mismatch", k))
    print("PASS: survivor sets match complete enumeration through 21.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="?", type=int, help="single odd size")
    parser.add_argument("--limit", type=int, default=71, help="inclusive odd upper limit")
    parser.add_argument("--portable", action="store_true", help="Python only, slower")
    parser.add_argument("--crosscheck", action="store_true", help="test all survivor sets through 21")
    args = parser.parse_args()
    if args.crosscheck:
        crosscheck(not args.portable and which("pwsh"))
        return
    last = args.k if args.k is not None else args.limit
    if last < 3 or last % 2 == 0:
        parser.error("choose an odd size at least 3")
    sizes = (last,) if args.k is not None else range(3, last+1, 2)
    tasks = {k: prepare(k) for k in sizes}
    if args.portable or not which("pwsh"):
        print("Backend: Python integer projections", flush=True)
        answers = {k: portable(k, *task[:2]) for k, task in tasks.items()}
    else:
        print("Backend: checked integer projections (PowerShell 7 / C#)", flush=True)
        answers = accelerated(tasks)
    outside = []
    total = 0
    for k, task in tasks.items():
        inside, gap = certify(k, task, answers[k])
        if not inside:
            outside.append(k)
        total += comb(k, k//2)
    print("Outside the single-block family among tested sizes:", outside)
    print("PASS: unique minimum modulo rotation for each tested size.")
    print("Number of labelled fixed-weight words covered (not iterated):", total)


if __name__ == "__main__":
    main()
