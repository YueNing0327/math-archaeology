import numpy as np, math
from itertools import product
def gram(x,y):
 a=np.arange(1,21)
 b=np.array([1/math.factorial(i) for i in a])
 delta=x[:,None,None,None]*a[None,None,:,None]-y[None,:,None,None]*a
 return (4/(4+delta**2)@b)@b
M=256
x=np.linspace(1,2,M+1)
u=x-1.5
nodes=np.round(np.linspace(0,M,21)).astype(int)
G=np.concatenate([gram(q,x) for q in np.array_split(x,10)])
ga=G[nodes][:,nodes]
# stable Euc coords in span of 21 nodes
Lc=np.linalg.cholesky(ga)
X=np.linalg.solve(Lc,G[nodes]).T
tail=np.maximum(0,np.diag(G)-np.sum(X*X,1))
BASIS=np.vander(2*u,7,increasing=True)
corners=np.array(list(product([0,1],repeat=5)))
def rising(w):
   c=np.ones((len(w),1))
   for y in w.T:
      c=np.pad(c,[(0,0),(1,0)])-np.pad(c*y[:,None],[(0,0),(0,1)])
   return np.pad(c,[(0,0),(0,1)])
def design(centers,rad,q=2.,k=3,shift=0.,tol=.001,steps=10):
   # all coordinates in real x-1.5
   w=(1+q*(u-shift)**2)**k
   Z=BASIS/w[:,None]
   p=rising(2*(centers+(2*corners-1)*rad))
   Y=np.linalg.pinv(Z)@X
   norm=np.linalg.norm(np.linalg.pinv(Y)@p.T,axis=0).max()
   val=np.prod(2*np.maximum(0,np.abs(u[:,None]-centers)-rad),1)/w
   weights=1/((tol*.5)**2+tol*val/norm)
   best=1.e9;record=None
   for i in range(steps):
     Y=np.linalg.solve(Z.T@(weights[:,None]*Z),Z.T@(weights[:,None]*X))
     norm=np.linalg.norm(np.linalg.pinv(Y)@p.T,axis=0).max()
     error=X-Z@Y
     d=np.sqrt((error*error).sum(1)+tail)
     t=val/norm
     theta=np.sqrt(2*tol*np.maximum(.5*tol,t))-np.maximum(.5*tol-t,0.)
     badness=d/theta
     if badness.max()<best:best=float(badness.max());record=(q,k,shift,Y,norm,theta)
     weights*=.05+badness**1.8
     weights/=weights.sum()
   return best,record

from pathlib import Path
import json
out=[]
def cover(a,b,d):
  if a>b+d:return
  i=np.arange(5)
  gap=((4-i)*a+i*b)
  left=np.maximum(0,gap//4-1)
  right=np.minimum(M,(gap+3)//4+d+1)
  centers=(right+left)/(2*M)-.5
  rad=(right-left)/(2*M)
  best=10;block=None
  if d<=32:
    shift=round(float(centers.mean())*10)
    opts=[(2,3,0),(4,2,0),(2.5,3,shift),(4,2,shift),(5,2,shift),(2,3,shift),(2.5,3,0),(5,2,0)]
    if d<=4:opts.extend((q,k,h) for q,k in [(2,3),(2.5,3),(4,2),(5,2),(6,2)] for h in range(-3,4))
    for q,k,h in dict.fromkeys(opts):
      val,(q,k,sh,Y,norm,theta)=design(centers,rad,q,k,h/20,steps=15 if d<=8 else 7)
      if val<best:
        best=val
        coeff=np.rint(np.linalg.solve(Lc.T,Y.T).T*10**12).astype(np.int64).tolist()
        block=[a,b,d,int(2*q),k,h,coeff]
      if best<.875:break
  if block and (best<.88 or (d<=2 and best<.94) or d==1):
    if best>=.94:print('hard',a,b,d,best)
    out.append(block)
  else:
    assert d>1
    for da in [0,d//2]:
      for db in [0,d//2]:cover(a+da,b+db,d//2)
if __name__=='__main__':
 cover(0,0,M)
 print('leaves',len(out))
 Path(__file__).with_name('six_run_boxes.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf8')
