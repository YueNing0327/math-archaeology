"""Numerical exploration; not a geometric certificate. Requires NumPy, PyMaxflow."""
import os,sys, pathlib
import numpy as np
import maxflow, itertools, time, json
rng=np.random.default_rng(720548)
def rows():
    options=[]
    for t in [0,.13,.25,.4,.6,.75,.85,.925,1.0,1.1,1.3,1.6,2.,8.]:
        options.append((t,1.,0,0))
    for t in [0.,.5,1,1.35]:
        for r in [.3,.6,.8,.9,1.]:
            options.append((t,1,r,0))
    for t in [0.,.45,1]:
        for r,s in [(.5,.5),(.9,.5),(1,1),(1,.75)]:
            options.append((t,1,r,s))
    for _ in range(36):
        options.append((rng.random()*1.4,1,rng.random(),rng.random()))
    return np.array(sorted(set((t,*col) for t,*cs in options for col in itertools.permutations(cs))))
def perms(i):
    return [i]+[j for j in range(4) if j!=i]
def gauss(order):
    nodes,weights=np.polynomial.legendre.leggauss(order)
    return (1+nodes)/2,weights/2
def fields(P,A,order=24):
    x,w=gauss(order)
    X=np.stack(np.meshgrid(x**P,x**P,x**P,indexing='ij')).reshape(3,-1).T
    W=(w[:,None,None]*w[None,:,None]*w[None,None,:]).ravel()
    row=A**P
    M=np.zeros((len(row),3))
    for k in range(len(row)):
        norm=row[k,0]+X @ row[k,1:]
        M[k]= (W*norm**(1/P-1))@ X * row[k,1:]
    return M/M.sum(axis=1)[:,None],M.sum(axis=1)
def matrix(A,Q):
    return np.stack([(np.column_stack((np.zeros(len(A)),Q)))[:,np.argsort(perms(i))] for i in range(4)])
def invariant(q):
    m=np.eye(4)-q.T
    m[-1]=1
    return np.linalg.solve(m,[0.,0.,0.,1.])
def expected(P,boxes,coeff,T,mode,step=3):
    u,w=gauss(step)
    x,y,z=boxes
    volume=np.outer(np.diff(x),np.diff(y)).ravel()[:,None]*np.diff(z)
    volume=volume.reshape(len(x)-1,len(y)-1,len(z)-1)
    xs=[((r[:-1,None]+np.diff(r)[:,None]*u)**P) for r in boxes]
    data=np.zeros((len(coeff),*volume.shape))
    if mode==0:
        for k,weights in enumerate(coeff**P):
            if weights[0]==0:continue
            # Stable normal reward (1 - partial_k)/sum q_ki; center it later.
            for a in range(step):
                X=weights[1]*xs[0][:,a,None,None]
                for b in range(step):
                    Y=weights[2]*xs[1][None,:,b,None]
                    for c in range(step):
                        Z=weights[3]*xs[2][None,None,:,c]
                        data[k]+=-weights[0]**(1/P)*np.expm1((1/P-1)*np.log1p((X+Y+Z)/weights[0]))*w[a]*w[b]*w[c]
        data/=T[:,None,None,None]
        data*=volume
        return -data+(np.sum(data,axis=(1,2,3))-1)[:,None,None,None]*volume,volume
    # Reorder coordinates on the face: active tangent, first passive, second passive.
    j=mode-1
    t,s=[k for k in range(3) if k!=j]
    for k,weights in enumerate(coeff**P):
        tmp=0
        v=weights[1]+weights[0]*boxes[j][1:,None,None]**P
        for b in range(step):
            for c in range(step):
                tmp+=w[b]*w[c]*(v+weights[2]*xs[t][None,:,b,None]+weights[3]*xs[s][None,None,:,c])**(1/P)
        data[k]=(tmp*np.diff(boxes[t])[None,:,None]*np.diff(boxes[s])[None,None,:]).transpose(np.argsort([j,t,s]))
    data/=T[:,None,None,None]
    return data,volume
def indices(shape):
    grids=np.arange(np.prod(shape)).reshape(shape)
    src=[];tar=[];bdy=[]
    for k in range(3):
        tmp=np.moveaxis(grids,k,0)
        src.append(tmp[:-1].ravel())
        tar.append(tmp[1:].ravel())
        bdy.append(tmp[-1].ravel())
    return src,tar,bdy
class Problem:
  def __init__(self,p,grid,order=3):
    self.p=p
    self.R=rows()
    self.grids=grid
    self.N=len(self.R)
    self.q,T=fields(p,self.R)
    self.Q=matrix(self.R,self.q)
    self.flow=(1-1e-9)*self.Q+1e-9/4
    self.data=[]
    for k in range(4):
        arr,W=expected(p,grid,self.R,T,k,order)
        self.data.append(arr.reshape(self.N,-1))
    self.W=W.ravel()
    self.src,self.tar,self.bdy=indices(W.shape)
    self.extra=np.array([self.data[j+1][:,b].sum(axis=1)-self.Q[j+1,:,0] for j,b in enumerate(self.bdy)])
    self.edges=np.stack(np.meshgrid(*[(v[1:]+v[:-1])/2 for v in grid],indexing='ij')).reshape(3,-1)
    self.gd=[self.data[j+1][:,self.src[j]] for j in range(3)]
    self.bd=[self.data[j+1][:,self.bdy[j]] for j in range(3)]
  def row(self,i,target,own=0):
    r=np.zeros(4)
    r[i]=own
    r[target]=1.
    r=r[perms(i)]
    return int(np.linalg.norm(self.R-r,axis=1).argmin())
  def measure(self,mask):
    mass=self.W@mask
    if mass==0 or mass>1-1e-10:return None
    result=[self.data[0]@mask/mass]
    for j in range(3):
        diff=np.abs(mask[self.src[j]]-mask[self.tar[j]])
        val=self.gd[j]@diff+self.bd[j]@mask[self.bdy[j]]
        result.append(val/mass-self.extra[j])
    return np.array(result)
  def policy(self,cost,init):
    idx=np.arange(4); row=init.copy()
    for _ in range(25):
        chain=self.flow[idx,row,:]
        # w+v_i=c_i+sum_j P_ij v_j; set v_0=0
        system=np.eye(4)-chain
        system[:,0]=1
        v=np.linalg.solve(system,cost[idx,row])
        value=v[0]
        v[0]=0
        updated=(cost+self.flow@v).argmin(axis=1)
        if np.array_equal(updated,row):break
        row=updated
    return value,row
  def cut(self,row,bias=None):
    idx=np.arange(4); chain=self.flow[idx,row,:]
    mix=invariant(chain)
    reward=self.W*(mix[1:]@self.extra[np.arange(3),row[1:]])-self.data[0][row[0]]*mix[0]
    if bias is not None: reward+=self.W*bias
    M=len(reward)
    g=maxflow.GraphFloat(M,3*M)
    nodes=g.add_nodes(M)
    for j in range(3):
        weights=mix[j+1]*self.data[j+1][row[j+1]]
        v=weights[self.src[j]]
        g.add_edges(self.src[j],self.tar[j],v,v)
        reward[self.bdy[j]]-=weights[self.bdy[j]]
    g.add_grid_tedges(nodes,np.maximum(reward,0),np.maximum(-reward,0))
    flow=g.maxflow()
    msk=(~g.get_grid_segments(nodes)).astype(float)
    return flow-np.maximum(reward,0).sum(),msk
def grid_default():
    t=.08251166652928973; g=(4/t)**(1/3)
    return [np.array(sorted([0,.03,.09,.19,.28,.38,.49,.6,.72,.82,.94,.97,1,a])) for a in [1-t,g*t/2,g*g*t/2]]
def sample(P):
    x,y,z=P.edges
    t=.08251166652928973; g=(4/t)**(1/3)
    return ((x>1-t)&(y<g*t/2)&(z<g*g*t/2)).astype(float)
def monitor(P):
    example=sample(P);init=np.array([P.row(0,1,8.),P.row(1,2),P.row(2,3),P.row(3,0)])
    C=P.measure(example)
    print("sample",P.p,C[np.arange(4),init],P.policy(C,init),P.cut(init)[0])
    print(P.R[init])
    return init
if __name__=='__main__':
    P=Problem(float(sys.argv[1]),grid_default())
    q=monitor(P)
    print('bank',P.N)
