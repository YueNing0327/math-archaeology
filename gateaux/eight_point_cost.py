"""任意八点的真差与投影差。旧标量窗口、乘子按文中列出的前轮引理使用。"""
import sys
import json
from fractions import Fraction as Q
from math import isqrt
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mass_angles as old
import verify_anchors as mult
from eight_sites_rank_nine import covers
import spectral as spec
from verify_correlation import require

S = 10**9
T = Q(974, 1000)
TRUE = Q(9, 10)
ETA = Q(6, 1000)
TAIL = Q(195, 1000)
SPANS = [(78, 93, 3167, 1230, 2071), (93, 100, 3167, 851, 2071), *old.BINS[1:]]


def down(a):
    return Q(a*S//1, S)


def root(a):
    require(a >= 0)
    return Q(isqrt(a*S*S//1), S)


def up(a):
    return root(a) + Q(1, S)


def windows():
    short = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    for g, interval in zip(short, ([0, 76], [52, 128]), strict=True):
        require(g['interval'] == interval and g['count'] == 7)
        x = g['nodes']
        require(len(x) == 7 and all(isinstance(v,int) and 0 <= v <= spec.M*spec.K for v in x))
        require(all(len(v) == 7 and all(type(c) is int for c in v) for v in g['axes']))
        V = spec.axis_vectors(g['axes'], [[spec.sample(i,j) for j in x] for i in x])
        h, depth = spec.uniform(g,V)
        lower = sum(root(Q(n,spec.P)) for n in g['w'])/h
        require(lower >= 2779)
        print('Seven-column window', interval, 'floor x1000', lower*1000//1, 'depth', depth)
    # rank-eight inequality after retaining the first eigenvalue
    full = [g for g in old.read('spectral') if g['interval'] == [0, 128]]
    require(len(full) == 1 and full[0]['count'] == 8)
    g = full[0]
    require(spec.check(g) >= 1464 and g['h'] <= 1771362000)
    require(sum(root(Q(n, spec.P)) for n in g['w'][1:]) >= Q(645621, 10**6))
    require(Q(2, 1) / Q(2779, 1000) < Q(72,100) < TRUE)
    require(Q(2, 1) / Q(2779, 1000) + Q(253, 1000) <= T)
    # B-r <= .253: endpoints of 0<=r<=1 and the remaining half-line.
    require(all((252418+224000*r)**2 <= 253000**2+506000*10**6*r for r in (0, 1)))
    require(617**2 < 506000)


def subdivided(vertices, depth=0):
    x, y, z, t, s, r = map(sum, zip(*vertices))
    u, v, w = 1, 1, 1
    for _ in range(8):
        u, v, w = x*u+t*v+s*w, t*u+y*v+r*w, s*u+r*v+z*w
        if covers(vertices, u, v, w):
            return 1, depth
    require(depth < 9)
    bit = 1 << (depth % 3)
    pieces = []
    for side in (0, 1):
        # Both children multiplied by 2. The old error shift is kept intact.
        child = [tuple(a+b for a, b in zip(row, vertices[(i & ~bit) + bit*side]))
                 for i, row in enumerate(vertices)]
        pieces.append(subdivided(child, depth+1))
    return sum(n for n, d in pieces), max(d for n, d in pieces)


def proposal():
    ops = old.proposal()
    y, H = old.read('rank_nine_operators')[1]
    rows = mult.coordinates(old.read('anchor_operators')['axes'])
    require(mult.angular(y, H, rows, 1237)[0] <= 91515)
    W = mult.scalar_kernel(mult.inverse(1237, H), rows)
    R = mult.secants(W)
    count = level = split = 0
    for a, b, c in product(range(18), range(24, 51), range(110, 128)):
        offsets = [sum(R[i][j] for j in (a,b,c)) for i in (a,b,c)]
        vertices = [(W[i][i]+offsets[0], W[j][j]+offsets[1], W[k][k]+offsets[2],
                     W[i][j], W[i][k], W[j][k]) for i, j, k in
                    product((a, a+1), (b, b+1), (c, c+1))]
        n, d = subdivided(vertices)
        count += n
        level = max(level, d)
        split += int(d > 0)
    print('New multiplier 1237: refined boxes', split, 'leaves', count, 'depth', level)
    require(ops[8] == (1000, 1245, 91600, y, -1527, 0))
    ops[8] = (1000, 1237, 91515, y, -1527, 0)
    return ops


def bounds(ops, span):
    start, end, F8, F7, R = span
    rows = [(Q(w,1000), Q(n,1000), Q(ep,10**6), Q(old.lower(y,start),old.S),
             Q(gap,1000), Q(face,1000)) for w,n,ep,y,gap,face in ops]
    return start, Q(F8,1000), Q(F7,1000), Q(R,1000), rows


def exclude(data, box=None, t=T, m=Q(1)):
    start, F8, G, R, ops = data
    if box is None:
        K, y = 1/TRUE, Q(1)
    else:
        l, r, x, y = box
        g = min(up(TAIL+ETA*r*r), Q(old.p_residual(int(r*old.S)+1), old.S))
        B = up(r*r+g*g)
        require(t+m*l > up(l*l+g*g))
        K = 1/(t+m*l-up(l*l+g*g))
        if K <= 1/TRUE:
            return True
        q = up(1-x*x)
    coeff = [(up(1+(1/w**2-1)*y*y)*n,ep,c,gap,face) for w,n,ep,c,gap,face in ops]
    b = Q(0)
    for _ in range(90):
        D = root(1+b*b)
        if max(F8*b, G*(b+D)) >= K:
            return True
        f = K - b*G
        if box is not None and b:
            require(r > 0)
            gterm = b*((D+Q(1,S))*g*q - b*t)
            if gterm <= 0:
                f = min(f, (1 - (m*m-1)*b*b + m*gterm/r)/t)
            if b*b*(1+b*b)*(1-(1+ETA)*y*y) >= TAIL*f*f:
                return True
            if f*f <= b*b*(G*G+1/(B*B)):
                return True
            if all((1+b*b)*(z*y+g*q)**2 <= b*b*(m*z+t)**2 for z in (l,r)):
                return True
        if f <= b*R:
            return True
        newG = G
        if b:
            inverse = (f/b)**2-G*G
            if inverse <= 0:
                return True
            room = Q(1771362,10**6)**2 - 1/inverse
            if room <= 0:
                return True
            newG = max(G, root(Q(645621,10**6)**2/room))
        lower = b
        for n, ep, c, gap, face in coeff:
            if gap and start < 93:
                continue
            if face and 2*f > face*(1+b*b):
                continue
            if gap < 0:
                if (-gap)*b < K or (not face and start < 126):
                    continue
            elif gap:
                J = Q(546 if gap == Q(694,1000) else 466,1000)
                if b*gap+D*root(gap*gap+(J*b)**2) < K:
                    continue
            lower = max(lower, min(Q(1), down((c-ep*f/D)/n)))
        if (lower,newG) == (b,G):
            return False
        b,G = lower,newG
    return False


def verify():
    windows()
    ops = proposal()
    require(T > TRUE)
    # r >= 1.5: use g^2 <= TAIL+ETA*r^2 up to r=4, then .617^2.
    require(all(TAIL+ETA*z*z < 2*z*(T-TRUE)+(T-TRUE)**2 for z in (Q(3,2),4)))
    require(Q(617,1000)**2 < 8*(T-TRUE))
    branches = [(T, Q(1)), (Q(83,100), Q(28,25)), (Q(13,20), Q(3,2))]
    for t, slope in branches:
        require(t+(slope-1)*Q(3,2) >= T)
    totals = [0]*len(branches)
    for span in SPANS:
        data = bounds(ops, span)
        require(exclude(data))
        counts = []
        for i, (t, slope) in enumerate(branches):
            todo = [(Q(0),Q(3,2),Q(0),Q(1),0)]
            count = depth = 0
            while todo:
                l,r,x,y,h = todo.pop()
                count += 1
                depth = max(depth,h)
                if exclude(data, (l,r,x,y), t, slope):
                    continue
                require(h < 46)
                if h % 2 == 0:
                    m = (l+r)/2
                    todo.extend([(l,m,x,y,h+1), (m,r,x,y,h+1)])
                else:
                    m = (x+y)/2
                    todo.extend([(l,r,x,m,h+1), (l,r,m,y,h+1)])
            totals[i] += count
            counts.append((count,depth))
        print('Span', span[0], 'to', span[1], 'true yes; (boxes,depth)', counts, flush=True)
    print('Total boxes', totals, 'true cutoff', TRUE, 'projected cutoff', T)


if __name__ == '__main__':
    verify()
