"""Optional NumPy search for two-group trial coefficients; not a proof.
Changing a grid or numerical library may change the result; use the exact
certificates to check every proposed box before adopting it.
"""
import numpy as np
from itertools import product
from math import factorial
vander=np.polynomial.chebyshev.chebvander


def profiles(raw,x):
    h=len(raw)
    y=(x-1)
    L=np.array([np.prod(np.array([(y-a)/(1-a) if k>=h-j else y for k,a in enumerate(raw)]),axis=0) for j in range(h+1)])
    return L


def gram(x):
    t=np.arange(1,16)
    c=np.array([1/factorial(k) for k in t])
    y=x[:,None]*t
    d=y[:,:,None,None]-y[None,None,:,:]
    G=np.einsum('ijkl,j,l->ik',4/(4+d*d),c,c)
    return (G+G.T)*.5


class Box:
    def __init__(self,lo,hi,order,N=49,nodes=None):
        if nodes is not None:
            self.s=(np.asarray(nodes)-lo)*2/(hi-lo)-1;N=len(nodes)
        else:self.s=np.linspace(-1,1,N)
        self.n=N
        self.x=1.5+.5*self.s
        self.H=vander(self.s,order-2)
        self.G=gram(1+(lo+(self.x-1)*(hi-lo))/128)
        h,S=np.linalg.eigh(self.G)
        self.V=S[:,h>1e-15]*np.sqrt(h[h>1e-15])
        self.I=np.eye(N)

    def optimize(self,lc,rc,deg=5,loops=60,rate=.4,verbose=False,reg=1e-15):
        s=self.s
        L=profiles(lc,self.x)
        R=profiles(rc,3-self.x)
        P=Q=len(lc)+1
        m=deg+1
        H=self.H
        B=vander(s,deg)
        K=P*Q
        A=np.zeros((3,K,self.n,(P+Q)*m))
        for k,(i,j) in enumerate(product(range(P),range(Q))):
            A[0,k,:,i*m:(i+1)*m]=B*R[j,:,None]
            A[1,k,:,(P+j)*m:(P+j+1)*m]=B*L[i,:,None]
        A[2]=A[0]+A[1]
        # scaled under positive objective denominator
        W=np.ones((K,self.n))
        norms=np.ones((3,K,self.n))*.0003
        best=None
        for it in range(loops):
            W=W/W.mean()
            w=W[None,:,:]/np.maximum(norms,1e-6)
            w=w/w.mean()
            V=H.T*w[:,:,None,:]
            M=np.linalg.solve(V@H,V)
            S=self.I-H@M
            G=(S.swapaxes(-1,-2)*w[:,:,None,:]@S)*self.G
            E=(A.swapaxes(-1,-2)@G@A).sum(axis=(0,1))
            C=(W[:,None,:]@A[2]).sum(axis=0)[0]
            d=np.linalg.solve(E+reg*np.eye(len(E)),C)
            Dr=A@d
            scale=Dr[2].mean()
            d/=scale
            Dr/=scale
            D=Dr[2]
            err=S@(Dr[:,:,:,None]*self.V)
            norms=np.linalg.norm(err,axis=-1)
            score=norms.sum(axis=0)/np.maximum(1e-5,D)
            val=score.max()
            if best is None or val<best[0]:best=(val,d.reshape(-1,m),W,Dr,norms,score,M,w)
            if it%10==0 and verbose:print(it,val,score.min(),D.min(),D.max(),np.unravel_index(score.argmax(),score.shape))
            W=W*np.clip((score/val),.1,1.)**rate
            W=W/W.mean()+1.e-5
        return best


def trial(lo,hi,left,right,nodes,deg=6,loops=78,rate=.37):
    """Return a non-certified grid score and integer JSON proposal."""
    obj=Box(lo,hi,7+len(left),nodes=nodes)
    result=obj.optimize(np.array(left)/(hi-lo),np.array(right)/(hi-lo),
                        deg=deg,loops=loops,rate=rate)
    score,d,_,_,_,_,_,weights=result
    def integers(v):
        return np.rint(1e10*v).astype('int64').tolist()
    return score,[list(nodes),integers(d),integers(weights)]


if __name__=="__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from eight_nine_panels import PANELS
    for lo,hi,left,right in PANELS:
        nodes=sorted(set(range(lo,hi+1,2))|{hi})
        print((lo,hi,left,right),trial(lo,hi,left,right,nodes)[0])
    outer=[5,15,32]
    print("Outer",trial(0,128,outer,outer,range(0,129,2),deg=5,loops=84,rate=.38)[0])
