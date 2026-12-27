"""Check numerical artifacts only. This is not a rigorous global proof."""
from coupled import *
import importlib.metadata

print('Versions:',sys.version.split()[0],np.__version__,importlib.metadata.version('PyMaxflow'))
grid=grid_default();masks=np.load('flagged.npy')
rows0=rows()
records=([260,5,265,26],[399,5,86,26])
for r, m, idx in zip((.19,.72),masks,records):
    coords=np.stack(np.meshgrid(*[g[1:] for g in grid],indexing='ij')).reshape(3,-1)
    match=((coords[0]<=r+1e-12)&(coords[1]<=r+1e-12)).astype(float)
    assert np.array_equal(match,m)
    print('rectangular candidate: side lengths',r,r,1,'cell count',m.sum())
    print('rows [self, other coordinates in order]',rows0[idx])
def coefficient(t,p):
    return 3*(4/t)**(1/3)-4-(1-1/p)*(1-t)/t*(1-(1-t)**p)
t=.08251166652928973
for p in (13.076,13.077):
    print('rectangular long-cycle control:',p,coefficient(t,p))
    # Force the same bank. Compare the discrete graph cut with the predicted sign.
    rng_spare=np.random.default_rng(720548)
    rng.bit_generator.state=rng_spare.bit_generator.state
    P=Problem(p,grid,5)
    idx=monitor(P)
    print('min cut',P.cut(idx)[0])
# Independently recompute the only nontrivial directional cost (i=2)
# directly on its rectangular area by quadrature with an unrelated rule.
for r, idx in zip((.19,.72),records):
    t,x0,x1,x3=rows0[idx[2]]
    p=13.076
    for n in (12,24,48,96):
        u,w=gauss(n)
        # exact quadrature setup for trial and reference costs:
        # T_2 = E ||(t,x0/r,x1*U,x3*V/r)|| on the two free coordinates.
        def avg(level0,level3):
            return w@((t**p+level0**p+(x1*u[:,None])**p+(level3*u[None,:])**p)**(1/p))@w
        trial=avg(x0/r,x3/r)
        base=sum(ww*avg(x0*s,x3) for s,ww in zip(u,w))
        print('ratio, order, T_2-F_2:',r,n,trial-base)
