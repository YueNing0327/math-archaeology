"""Generate and check integer certificates. Requires NumPy for search only.

From the repository root:
python -B kempe/cognates/triples/search.py
Optional: add --save PATH.jsonl.gz to export integer witnesses.
"""
import os
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name] = '1'

import argparse
import gzip
import json
from functools import lru_cache
import numpy as np

if __package__:
    from . import check
else:
    import check


signs = np.array(check.SIGNS,dtype=float)
rs = np.array(check.TREND,dtype=float).T/check.Q


@lru_cache(None)
def sample(n):
    x = 53-28*np.cos(np.linspace(0,np.pi,n))
    q = np.array([(x-lo)*(hi-x)/c for (lo,hi),c in zip(check.LIMITS,check.QC)])
    roots = np.array([np.sqrt(q[i]*q[j]) for i,j in check.PAIRS]).T
    return np.column_stack([x/53, -np.ones(n), -(x/53)**2]), roots


def frames(a,b,marks):
    P,H=marks
    return np.tile(P,(3,1)),(signs[[0,a,b],None,:]*H).reshape(-1,36)


def weak(a,b):
    """Separate the common quadratic trend, then keep a weak 3-space."""
    X,F=frames(a,b,sample(41))
    p=np.linalg.lstsq(X,F,rcond=None)[0]
    _,_,h=np.linalg.svd(F-X@p,full_matrices=False)
    return np.column_stack((h[-3:],-h[-3:]@p.T))


def peak(u,a,b,N=209):
    P,H=sample(N)
    table=H@(signs[[0,a,b],None,:]*u[None,:,:36]).transpose(0,2,1)
    return np.max(np.linalg.norm(table+(P@u[:,36:].T),axis=-1))


def improve(a,b,u,n,steps,stop):
    """Iterative reweighting for a small uniform vector residual."""
    X,F=frames(a,b,sample(n))
    L=np.column_stack([F,X])
    co=np.linalg.qr(u[:,:36].T,mode='complete')[0][:,3:]
    sub=np.block([[co,np.zeros((36,3))],[np.zeros((3,33)),np.eye(3)]])
    R=L@u.T
    Q,B=np.linalg.qr(L@sub)
    w=np.ones(len(L))
    for _ in range(steps):
        qt=Q.T*w
        coeff=np.linalg.solve(qt@Q,qt@R)
        norm=np.sqrt(np.sum((R-Q@coeff)**2,axis=1))
        if norm.max()<stop:
            break
        w*=np.maximum(norm/norm.max(),1e-4)
        w=w/w.mean()+1e-8
    result=u-(sub@np.linalg.solve(B,coeff)).T
    return np.linalg.solve(np.linalg.qr(result[:,:36].T)[1].T,result)


def restrict(v,g):
    r=v[:,37:]+v[:,:36]@(rs*signs[g,:,None])
    h=np.cross(r[:,0],r[:,1])
    if np.linalg.norm(h)<1e-13:
        h=np.linalg.svd(r.T)[2][-1]
    z=h@v
    return (z/np.linalg.norm(z[:36]))[None]


def single(a,b,g,n=91):
    X,F=frames(a,b,sample(n))
    S=rs.T*signs[g]
    P=X[:,0:1]
    F=F-X[:,1:]@S
    pp=P.T@F/(P.T@P)
    _,_,R=np.linalg.svd(F-P@pp,full_matrices=False)
    h=R[-1:]
    return np.column_stack([h,-h@pp.T,-h@S.T])


def refine(a,b,g,u,n=91,stop=3.1e-9):
    X,F=frames(a,b,sample(n))
    S=rs.T*signs[g]
    F=F-X[:,1:]@S
    co=np.linalg.qr(u[:,:36].T,mode='complete')[0][:,1:]
    L=np.column_stack([F,X[:,:1]])
    sub=np.block([[co,np.zeros((36,1))],[np.zeros((1,35)),np.ones((1,1))]])
    R=L@u[:,:37].T
    Q,B=np.linalg.qr(L@sub)
    w=np.ones(len(L))
    for _ in range(35):
        qt=Q.T*w
        coeff=np.linalg.solve(qt@Q,qt@R)
        norm=np.abs((R-Q@coeff)[:,0])
        if norm.max()<stop:
            break
        w*=np.maximum(norm/norm.max(),1e-4)
        w=w/w.mean()+1e-8
    v=u[:,:37]-(sub@np.linalg.solve(B,coeff)).T
    v/=np.linalg.norm(v[0,:36])
    return np.column_stack([v,-v[:,:36]@S.T])


# The following barrier solver is only a witness finder. No convergence
# claim, singular value estimate, or stopping criterion is used as proof.
def newton(A,P,mu,w):
    for _ in range(32):
        J=A.T@(w[:,None]*A)-P
        B=A@np.linalg.inv(J)@A.T
        g=1-mu*(np.diag(B)+1/w)
        Hess=mu*(B**2+np.diag(1/w**2))
        dw=np.linalg.solve(Hess,-g)
        if -dw@g/mu < 2e-8:break
        E=np.linalg.inv(np.linalg.cholesky(J))
        dJ=E@(A.T@(dw[:,None]*A))@E.T
        e=np.hstack([np.linalg.eigvalsh(dJ),dw/w])
        step=min(1.,-.99/e.min()) if e.min()<0 else 1.
        while step>1e-11 and step*dw.sum()-mu*np.log1p(e*step).sum()>.1*(dw@g)*step:
            step*=.5
        w=w+step*dw
    return w

def solve(a,b,g,N,nr=8,debug=False):
    X,F=frames(a,b,sample(N))
    S=rs.T*signs[g]
    L=np.column_stack([F-X[:,1:]@S,X[:,:1]])
    Y,d,vt=np.linalg.svd(L,full_matrices=False)
    V=vt.T/d
    W=V[:36].T@V[:36]
    scale=np.trace(W)
    W/=scale
    pts=np.unique(np.round(np.linspace(0,N-1,48)).astype(int))
    keep=np.hstack([pts+i*N for i in range(3)])
    w=np.ones(len(keep))*2*len(Y)/len(keep)
    for t in range(nr):
        mu=10.**(-2-t)
        for _ in range(15):
            w=newton(Y[keep],W,mu*len(Y),w)
            J=Y[keep].T@(w[:,None]*Y[keep])-W
            inv=mu*len(Y)*np.linalg.inv(J)
            grad=np.sum((Y@inv)*Y,axis=1)
            violations=grad>1.0002
            violations[keep]=False
            bad=np.where(violations)[0]
            act=[i for i in bad if ((i%N==0 or grad[i]>=grad[i-1]) and (i%N==N-1 or grad[i]>=grad[i+1]))]
            if not act:break
            w=np.hstack([w,np.ones(len(act))*mu*len(Y)]);keep=np.hstack([keep,act])
        lower=1e9/np.sqrt(scale*w.sum())
        upper=1e9*np.sqrt(grad.max()/np.trace(inv@W)/scale)
        if debug:print(t,len(keep),len(w[w>len(Y)*mu**.5]),lower,upper)
        full=np.zeros(len(Y));full[keep]=w/w.sum()
        if t<nr-1:
            active=w>mu*len(Y)*1.7
            if sum(active)<75: continue
            keep,w=keep[active],w[active]
            w=w*(1+mu*sum(~active)*6)
            while np.linalg.eigvalsh(Y[keep].T@(w[:,None]*Y[keep])-W)[0]<=1e-11:
                w*=1.3
                if w.max()>len(Y)*10:raise ValueError(t)
    e,D=np.linalg.eigh((inv+inv.T)*.5)
    U=(V@D[:,e>1e-10*e.max()]*np.sqrt(e[e>1e-10*e.max()])).T
    U/=np.linalg.norm(U[:,:36])
    return float(lower),float(upper),np.column_stack([U,-U[:,:36]@S.T]),full


def try_one(a,b,g,u,max_grid):
    width=39 if g == check.FAMILY else 37
    data=np.rint(u[:,:width]*check.SCALE).astype(np.int64).tolist()
    target=check.limit(a,b,g)
    estimate=peak(u,a,b)*1e12
    if estimate>target+5:
        return None
    count=256
    while count<max_grid and estimate>(target-7)*(1-7950/count**2):
        count*=2
    while count<=max_grid:
        cap=check.lag_bound(target,count)
        score=check.mesh_bound(a,b,g,data,count)
        if score is not None and score<cap*cap:
            return [a,b,g],count,data
        if score is None or score>=check.lag_bound(target,max_grid)**2:
            break
        count*=2
    return None


def make(a,b,choices,verbose=False):
    u=weak(a,b)
    f=check.FAMILY
    cert=try_one(a,b,f,u,256)
    if not cert:
        v=improve(a,b,u,95,21,3.1e-9)
        cert=try_one(a,b,f,v,512)
    if not cert:
        v=improve(a,b,u,171,64,3.65e-9)
        cert=try_one(a,b,f,v,1024)
    if cert:
        yield cert
        return
    for g in choices:
        cert=try_one(a,b,g,restrict(v,g),512)
        if not cert:
            h=single(a,b,g)
            cert=try_one(a,b,g,h,256)
        if not cert:
            cert=try_one(a,b,g,refine(a,b,g,h),512)
        if not cert:
            for n,steps,limit in ((129,4,512),(385,5,1024),(1025,6,4096),
                                   (2049,7,8192),(4097,8,8192)):
                lo,hi,z,_=solve(a,b,g,n,steps)
                cert=try_one(a,b,g,z,limit)
                if verbose and n>=385:
                    print('barrier',a,b,g,n,lo,hi,peak(z,a,b,2049)*1e9,bool(cert),flush=True)
                if cert:
                    break
        if not cert:
            raise ArithmeticError(f'No witness found: {(a,b,g)}')
        yield cert


def generate(out=None,verbose=False):
    for i,(a,b,choices) in enumerate(check.groups()):
        if verbose and i%500==0:
            print('Generating group',i,a,b,len(choices),flush=True)
        for record in make(a,b,choices,verbose):
            if out:
                out.write(json.dumps(record,separators=(',',':'))+'\n')
            yield record


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save', help='new .jsonl.gz file for optional independent validation')
    p.add_argument('--verbose',action='store_true')
    args=p.parse_args()
    if args.save:
        with gzip.open(args.save,'xt',encoding='ascii') as out:
            check.verify(generate(out,args.verbose))
    else:
        check.verify(generate(None,args.verbose))


if __name__=='__main__':
    main()
