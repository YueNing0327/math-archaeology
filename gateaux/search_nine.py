"""Exploratory (not certified) tangent search for n=9, m=7.

Requires numpy. Inputs are reproducible integer positions on a fine lattice;
the proof script is separate and only needs Python's standard library.
"""
from math import factorial
import numpy as np

N = 400
SIGNS = np.where((np.arange(256)[:, None] >> np.arange(8)) & 1, -1, 1)
SIGNS = np.concatenate([np.ones((256, 1), int), SIGNS], axis=1)
STAYS = (SIGNS[:, :-1] == SIGNS[:, 1:]).sum(axis=1)
LEFT, RIGHT = np.triu_indices(9, 1)


def grid():
    x = 1 + np.arange(N+1)/N
    g = np.zeros((N+1, N+1))
    for i in range(1, 17):
        for j in range(1, i+1):
            a = 4/(4+(i*x[:, None]-j*x[None, :])**2)/(factorial(i)*factorial(j))
            g += a if i == j else a+a.T
    return g


def signed(g, x, signs):
    return g[x[:, :, None], x[:, None, :]] * signs[:, :, None]*signs[:, None, :]


def mv(a, x):
    return (a @ x[:, :, None])[:, :, 0]


def dot(x, y):
    return (x*y).sum(axis=1)


def inverse(h):
    q = np.linalg.inv(h)
    return (q+q.transpose(0, 2, 1))/2


def lower_projection(q, v, floor):
    # Produce feasible initial masses by freezing one low coordinate at a time.
    # v is unconstrained; we do not require the best possible projection.
    r = v.copy()
    P = q.copy()
    free = np.ones(r.shape, bool)
    for _ in range(9):
        a = P.sum(axis=2)
        p = r + a*((1-r.sum(axis=1))/a.sum(axis=1))[:, None]
        j = np.where(free, p, np.inf).argmin(axis=1)
        b = np.flatnonzero(p[np.arange(len(p)), j] < floor - 1.e-12)
        if not len(b):
            break
        i = j[b]
        c = P[b, i]
        den = P[b, i, i]
        r[b] += c*((floor-r[b, i])/den)[:, None]
        free[b, i] = False
        P[b] -= (c/den[:, None])[:, :, None]*c[:, None, :]
        P[b, i, :] = P[b, :, i] = 0.
    return p


def tangent(h, Q, p):
    # All active 7-tuples are complements of pairs (LEFT, RIGHT).
    # Return the smallest admissible margin and the minimizing dropped pair.
    force = np.sqrt(dot(p, mv(h, p)))
    a = Q.sum(axis=2)
    c = a.sum(axis=1)
    i, j = LEFT, RIGHT
    U, V, W = Q[:, i, i], Q[:, i, j], Q[:, j, j]
    d = U*W-V*V
    x1 = (W*p[:, i]-V*p[:, j])/d
    x2 = (U*p[:, j]-V*p[:, i])/d
    y1 = (W*a[:, i]-V*a[:, j])/d
    y2 = (U*a[:, j]-V*a[:, i])/d
    E = p[:, i]*x1+p[:, j]*x2
    B = 1.-a[:, i]*x1-a[:, j]*x2
    C = c[:, None]-a[:, i]*y1-a[:, j]*y2
    rt = np.sqrt(np.maximum(0., B*B+C*E))
    with np.errstate(divide='ignore', invalid='ignore'):
        t = np.where(B > 0., E/(B+rt), (rt-B)/C)
    z = p[:, None]+t[:, :, None]*a[:, None]
    z -= (x1+t*y1)[:, :, None]*Q[:, i, :]
    z -= (x2+t*y2)[:, :, None]*Q[:, j, :]
    z = z.transpose(0, 2, 1)
    z[:, i, np.arange(len(i))] = z[:, j, np.arange(len(j))] = 0.
    t[z.min(axis=1) < -1.e-8] = np.inf
    k = t.argmin(axis=1)
    value = t[np.arange(len(k)), k]/force
    value[~np.isfinite(value)] = -1.
    return value, force, k


def positions(rng, num, gap, drift=0):
    slack = N-8*gap
    a = rng.dirichlet(np.full(8, 3.), size=num)
    width = rng.integers(0, min(drift, slack)+1, size=(num, 1))
    i = rng.integers(0, width+1)
    return np.column_stack([i, i+np.rint(a.cumsum(axis=1)*(slack-width))
                            +gap*np.arange(1, 9)]).astype(int)



def optimize(g, rng, sign_ids, trials, parents, steps, gap, floor):
    sign_ids = np.array(sign_ids)
    ids = np.repeat(sign_ids, trials)
    x = positions(rng, len(ids), gap, 35)
    s = SIGNS[ids]
    h = signed(g, x, s)
    q = inverse(h)
    p = lower_projection(q, np.zeros_like(x, float), floor)
    value, force, _ = tangent(h, q, p)

    def keep(x, p, value, force):
        # New population is sorted independently inside every sign class.
        score = value.reshape(len(sign_ids), -1)
        top = np.argsort(-score, axis=1)[:, :parents]
        i = (top + np.arange(len(sign_ids))[:, None]*score.shape[1]).ravel()
        return x[i], p[i], value[i], force[i]

    x, p, value, force = keep(x, p, value, force)
    ids = np.repeat(sign_ids, trials)
    best = [float(value.max())]
    for step in range(steps):
        source = np.tile(np.arange(parents), (len(sign_ids), trials//parents))
        selector = (source + np.arange(len(sign_ids))[:, None]*parents).ravel()
        x0, p0 = x[selector], p[selector]
        s = SIGNS[ids]
        # Move an arbitrary subset of positions. Keep endpoints free.
        temp = .05 + .95*(1-step/steps)**1.8
        move = rng.random(size=len(s)) < (.30+.35*temp)
        dx = rng.normal(0., 13*temp, x0.shape)
        dx *= (rng.random(x0.shape) < .55) & move[:, None]
        x1 = np.clip(x0 + np.rint(dx).astype(int), 0, N)
        ok = (np.diff(x1, axis=1).min(axis=1) >= gap)
        x1[~ok] = x0[~ok]
        H = signed(g, x1, s)
        Q = inverse(H)
        # Project the old resultant into the new span before mutating masses.
        mix = g[x1[:, :, None], x0[:, None, :]]*s[:, :, None]*s[:, None, :]
        v = mv(Q, mv(mix, p0))
        stable = (v.sum(axis=1) > .2)
        v[stable] /= v[stable].sum(axis=1)[:, None]
        v[~stable] = p0[~stable]
        v[(x1 == x0).all(axis=1)] = p0[(x1 == x0).all(axis=1)]
        # Perturb along low-cost full and frozen-coordinate Schur directions.
        W = Q.copy()
        b = np.flatnonzero(rng.random(len(Q)) < .70)
        jj = rng.integers(0, 9, size=len(b))
        jj[:len(b)//2] = p0[b[:len(b)//2]].argmin(axis=1)
        col = Q[b, jj]
        W[b] -= (col/Q[b, jj, jj, None])[:, :, None]*col[:, None, :]
        W[b, jj, :] = W[b, :, jj] = 0.
        vec = rng.normal(size=p0.shape)
        unit = mv(W, vec)
        norm = np.sqrt(np.maximum(1.e-16, dot(unit, vec)))
        amount = np.minimum(force[selector], .006)*rng.uniform(.0, 2., size=len(vec))*temp
        v += unit*(amount/norm)[:, None]
        good = (v.sum(axis=1) > .1)
        v[good] /= v[good].sum(axis=1)[:, None]
        v[~good] = p0[~good]
        P = lower_projection(Q, v, floor)
        score, length, _ = tangent(H, Q, P)
        score[(P.min(axis=1) < floor-1.e-6) | (np.abs(P.sum(axis=1)-1.)>1.e-7)] = -1.
        def join(old, new):
            shape = (len(sign_ids), -1)+old.shape[1:]
            return np.concatenate([old.reshape(shape), new.reshape(shape)],axis=1).reshape((-1,)+old.shape[1:])
        x, p, value, force = keep(join(x, x1), join(p, P), join(value, score), join(force, length))
        if step%10 == 9:
            best.append(float(value.max()))
    last = np.arange(len(sign_ids))*parents
    return x[last], p[last], value[last], force[last], best


def report(result, ids, full=False):
    x, p, value, force, best = result
    print("best path", np.round(np.array(best)*1.e6, 3))
    for k in range(9):
        a = np.flatnonzero(STAYS[ids] == k)
        if not len(a):
            continue
        j = a[value[a].argmax()]
        print("repeat", k, "tested", len(a), "best", round(float(value[j])*1.e6, 5),
              "sign", int(ids[j]), "norm", round(float(force[j]), 7))
        if full or k<=2:
            print("   x", x[j].tolist())
            print("   s", SIGNS[ids[j]].tolist())
            print("   p", np.rint(p[j]*10**11).astype(np.int64).tolist())

if __name__ == "__main__":
    g = grid()
    cases = [
        (np.arange(256), 16, 4, 42, 18, .025, 1708),
        (np.flatnonzero(STAYS <= 1), 320, 16, 100, 26, .040, 1727),
        (np.flatnonzero(STAYS <= 1), 240, 12, 100, 14, .015, 1889),
        (np.flatnonzero(STAYS == 0), 480, 24, 150, 16, .025, 1914),
    ]
    for ids, trials, parents, steps, gap, floor, seed in cases:
        print("seed", seed, "gap", gap, "floor", floor,
              "candidates", len(ids)*trials*(steps+1), flush=True)
        result = optimize(g, np.random.default_rng(seed), ids, trials, parents, steps, gap, floor)
        report(result, ids)
