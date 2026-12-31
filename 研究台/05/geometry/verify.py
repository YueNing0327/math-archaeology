"""Integer checks of the parabola note. Standard library only; no external reads.
Run: python -I -B verify.py
"""
from itertools import combinations, product
from math import comb, factorial, gcd
import json


def need(check, detail):
    if not check:
        raise ValueError(detail)


def cross(a, b, c):
    """Signed area * 2 times the positive denominator of c."""
    x, y, w = c
    return (b[0]-a[0])*(y-w*a[1]) - (b[1]-a[1])*(x-w*a[0])


def point(a):
    return a[0], a[1], 1


def parabola(a):
    return a, a*a


def triple_contains(a, b, c, z, strict):
    signs = (cross(a,b,z), cross(b,c,z), cross(c,a,z))
    return min(signs) >= int(strict) or max(signs) <= -int(strict)


def check_outer(points):
    for a,b,c in combinations(points,3):
        need(cross(a,b,point(c)), ("collinear",a,b,c))


def bound(k):
    t = k-1
    return 4*t+1 + (2 if t in (0,1) else 1 if t in (2,3,5) else 0)


def wrapped_bound(t):
    return 12 if t==1 else 9*t + int(t<26)


def wrapped_check(t):
    """No rounding-lemma shortcuts: scan distances to both inner classes.
    A contiguous choice with those distances minimizes each outer constraint.
    """
    w0 = wrapped_bound(t)
    best = w0+1
    for x in range(1,w0):
        for z in range(1,w0-x+1):
            h = (x+t)*(z+t)+1
            u,v = 1+h//z, 1+h//x
            best = min(best,u+v+t-1)
    need(best==w0,("wrapped width",t,best))
    x,z = (t,t) if t<26 else (t+4,t+1)
    h = (x+t)*(z+t)+1
    u,v = 1+h//z,1+h//x
    A = list(map(parabola,range(-x-t,-x+1)))
    B = list(map(parabola,range(z,z+t+1)))
    C = list(map(parabola,[-u,*range(v,v+t)]))
    need(max(C)[0]-min(C)[0]==best, ("wrap gap", t))
    if t<=30:
        check_outer([*A,*B,*C,(0,h)])
        for a,b,c in product(A,B,C):
            need(triple_contains(a,b,c,(0,h,1),True), ("wrap root",t))
    return best


def canonical(k):
    t = k-1
    if not t:
        x,z = 1,2
    elif t == 1:
        x,z = 2,3
    elif t in (2,3,5):
        x,z = t+1,t+1
    elif t%2:
        x,z = t-1,t+2
    else:
        x,z = t,t+1
    p = t//2
    parameters = [*range(-x-t,-x+1), *range(-p,t-p+1), *range(z,z+t+1)]
    return parameters, (0,x*z-1)


def check_construct(k):
    ts, root = canonical(k)
    pts = list(map(parabola, ts))
    need(max(ts)-min(ts)==bound(k) and len(set(ts))==3*k, ("width",k))
    check_outer(pts+[root])
    A,B,C = pts[:k], pts[k:2*k], pts[2*k:]
    for a,b,c in product(A,B,C):
        need(triple_contains(a,b,c,point(root),True), (k,a,b,c))


def colour_tests(k):
    """All equal colour partitions up to colour permutation. No contiguity assumption."""
    arc = set(range(3*k))
    for rest_a in combinations(range(1,3*k),k-1):
        A = (0,*rest_a)
        left = sorted(arc.difference(A))
        for rest_b in combinations(left[1:],k-1):
            B = (left[0],*rest_b)
            C = sorted(arc.difference(A,B))
            yield tuple(tuple(sorted(t)) for t in product(A,B,C))


def scan(k):
    """Search every translation-normalized parameter set and every colouring.
    Candidate root masks computed directly from triangle areas, not the proved inequalities.
    """
    tests = list(colour_tests(k))
    results = {}
    nsets = patterns = root_cases = 0
    for width in range(3*k-1,bound(k)+1):
        pts = list(map(parabola,range(width+1)))
        roots = [(u,v,1) for u in range(1,width) for v in range(u*u+1,width*u)]
        tri = {}
        for abc in combinations(range(width+1),3):
            a,b,c = [pts[i] for i in abc]
            tri[abc] = sum(1<<i for i,z in enumerate(roots) if triple_contains(a,b,c,z,True))
        npts = hits = 0
        for mid in combinations(range(1,width),3*k-2):
            ts = (0,*mid,width)
            nsets += 1
            patterns += len(tests)
            root_cases += len(roots)*len(tests)
            masks = {(i,j,l):tri[ts[i],ts[j],ts[l]]
                     for i,j,l in combinations(range(3*k),3)}
            for rainbow in tests:
                candidates = (1<<len(roots))-1
                for face in rainbow:
                    candidates &= masks[face]
                    if not candidates:
                        break
                if candidates:
                    hits += 1
                    npts += candidates.bit_count()
                    while candidates:
                        bit = candidates & -candidates
                        c = roots[bit.bit_length()-1]
                        check_outer([pts[i] for i in ts]+[c[:2]])
                        candidates -= bit
        results[width] = dict(colourings=hits,with_root=npts)
        need(bool(npts)==(width==bound(k)), (k,width,npts))
    return dict(k=k,sets=nsets,colourings=patterns,integer_root_trials=root_cases,by_width=results)


def tight_count(t):
    """At W=4t+1 count directly via central starting point, no parity filter."""
    count = 0
    for x in range(1,t+1):
        z = 2*t+1-x
        for start in range(1-x,z-t):
            lo = max(0, (x+t)*(start+t), -(z+t)*start)
            count += max(0,x*z-lo-1)
    predicted = 0
    for a in range(t):
        if ((a+1)//2-t)%2:
            continue
        numerator = 2*t - 3*a*(a+1)
        need(numerator%4==0, ("parity",t,a))
        predicted += max(0,numerator//4-1)
    need(predicted==count and bool(count)==(bound(t+1)==4*t+1), ("tight",t,predicted,count))
    return count


def segment_intersection(a,b,c,d):
    """Proper intersection only; the input has no three collinear points."""
    e,f = cross(c,d,point(a)),cross(c,d,point(b))
    if e*f>=0 or cross(a,b,point(c))*cross(a,b,point(d))>=0:
        return None
    x = e*b[0]-f*a[0]
    y = e*b[1]-f*a[1]
    w = e-f
    denom = gcd(x,y,w)*(1 if w>0 else -1)
    return x//denom,y//denom,w//denom


def all_partitions(pts,k,record=False):
    """Direct unlabelled enumeration via restricted growth strings.
    Every common root is a singleton or a crossing of two disjoint segments:
    without a singleton there are at least two two-point blocks.
    """
    check_outer(pts)
    N,r = len(pts),k+1
    need(N==3*k+1, "number of points")
    roots = {point(a) for a in pts}
    for a,b,c,d in combinations(pts,4):
        for row in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
            z = segment_intersection(*row)
            if z is not None:
                roots.add(z)
    roots = sorted(roots)
    full = (1<<len(roots))-1
    masks = [0]*(1<<N)
    for i,p in enumerate(pts):
        masks[1<<i] = 1<<roots.index(point(p))
    for i,j in combinations(range(N),2):
        a,b = pts[i],pts[j]
        mask = 0
        for h,z in enumerate(roots):
            x,y,w = z
            if (not cross(a,b,z) and (x-w*a[0])*(x-w*b[0])<=0
                    and (y-w*a[1])*(y-w*b[1])<=0):
                mask |= 1<<h
        masks[(1<<i)|(1<<j)] = mask
    for i,j,l in combinations(range(N),3):
        abc = pts[i],pts[j],pts[l]
        masks[(1<<i)|(1<<j)|(1<<l)] = sum(1<<h for h,z in enumerate(roots)
                                                 if triple_contains(*abc,z,False))
    for group in range(1,1<<N):
        if group.bit_count()>=4:
            bits = group
            while bits:
                bit = bits & -bits
                masks[group] |= masks[group-bit]
                bits -= bit

    total = good = singleton = rainbow = 0
    evidence = []
    groups = [0]*r
    extra = 1<<(N-1)
    colours = [((1<<k)-1)<<(i*k) for i in range(3)]
    def visit(i,used):
        nonlocal total, good, singleton, rainbow
        if used+N-i<r:
            return
        if i==N:
            total += 1
            mask = full
            for g in groups:
                mask &= masks[g]
                if not mask:
                    return
            good += 1
            if record:
                root = roots[(mask & -mask).bit_length()-1]
                evidence.append({"groups":["".join(str(i+1) for i in range(N) if g>>i&1)
                                           for g in groups], "root_xyw":root})
            if extra in groups:
                singleton += 1
                if all(g==extra or all(g & A for A in colours) for g in groups):
                    rainbow += 1
            return
        bit = 1<<i
        for j in range(min(used+1,r)):
            groups[j] |= bit
            visit(i+1,max(used,j+1))
            groups[j] ^= bit
    visit(0,0)
    stirling = sum((-1)**(r-i)*comb(r,i)*i**N for i in range(r+1))//factorial(r)
    need(total==stirling, ("missing partitions",N,total,stirling))
    result = dict(k=k,partitions=total,valid=good,singleton=singleton,rainbow=rainbow)
    if record:
        result["evidence"]=evidence
    return result


def report():
    small = [scan(k) for k in range(1,5)]
    for k in range(1,31):
        check_construct(k)
    tight = [tight_count(t) for t in range(1,301)]
    wrapped = [wrapped_check(t) for t in range(1,61)]
    totals = []
    for k in range(1,5):
        ts,z = canonical(k)
        found = all_partitions([*map(parabola,ts),z],k)
        need(found["valid"]==found["rainbow"]==factorial(k)**2,found)
        totals.append(found)
    ts,z = canonical(2)
    others = [*map(parabola,ts),(6,8)]
    outside = all_partitions(others,2,True)
    need(outside["singleton"]==0 and outside["valid"]==7, outside)
    return dict(checked=True, translation_normalized_scans=small, constructors_through_k=30,
                wrapped_scan_through_t=60, wrapped_at_t_24_to_27=wrapped[23:27],
                tight_recount_through_k=301, counts_for_t_1_to_20=tight[:20],
                all_partitions=totals, other_extra_point=outside)


if __name__=="__main__":
    print(json.dumps(report(),indent=2))
