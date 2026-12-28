import numpy as np
from math import factorial
N=20
f=np.array([1/factorial(i) for i in range(1,N+1)])
ww=np.arange(1,N+1)
def gm(x,y):
 z= (x[...,None]*ww)[...,None,None]-(y[...,None]*ww)[...,None,None,:,:]
 return np.sum(4/(4+z*z)*f*f[:,None,None],axis=(-3,-1))
def calc(xx,p):
 G=gm(xx,xx);H=G*p**.5
 k,U=np.linalg.eigh(p[:,None]**.5*H)
 a=np.r_[k[7:].sum() if len(k)>8 else k[0],k[1:]]
 L=sum(1/a)**.5;S=sum(1/a[1:])**.5
 w=np.r_[1/L,np.ones(7)*(1/L+1/S)]/a**2
 A=(p[:,None]**.5*U[:,1:])/(k[1:]**.5)
 def eval(t,with_derivative=False):
  V=gm(t,xx)@A
  W=w[0]*np.diag(gm(t,t))-V**2@(w[0]-w[1:])
  if with_derivative:
   def dg(x,y):
    z=(x[...,None]*ww)[...,None,None]-(y[...,None]*ww)[...,None,None,:,:]
    return np.sum(-8*z/(4+z*z)**2*f*f[:,None,None]*ww[:,None,None],axis=(-3,-1))
   dV=dg(t,xx)@A
   dW=w[0]*2*np.diag(dg(t,t))-2*(dV*V)@(w[0]-w[1:])
   return W,dW
  return W
 return L,S,k,w,A,eval
def find(a,b):
 def calc_z(z,final=False):
  xx=np.r_[a,z[:6],b];p=np.r_[z[6:],1-z[6:].sum()]
  L,S,k,w,A,E=calc(xx,p)
  if final: return xx,p,L,S,k,w,A,E
  W,dW=E(xx,True)
  return np.r_[dW[1:-1]/40,W[:-1]-(L+S)]
 z=np.r_[a+(b-a)*np.array([12,33,53,74,95,117])/128,np.array([.09,.169,.148,.133,.129,.126,.132])]
 for j in range(8):
  v=calc_z(z)
  H=np.array([(calc_z(z+delta)-calc_z(z-delta))/2e-5 for delta in np.eye(13)*1e-5]).T
  z-=np.linalg.solve(H,v)
  if np.linalg.norm(v)<1e-4:break
 return calc_z(z,True)
def calc7(xx,p):
 G=gm(xx,xx);H=G*p**.5
 k,U=np.linalg.eigh(p[:,None]**.5*H)
 a=np.r_[k[0],k[1:]]
 L=sum(1/a)**.5;S=sum(1/a[1:])**.5
 w=np.ones(7)/L/a**2
 A=(p[:,None]**.5*U[:,1:])/(k[1:]**.5)
 def eval(t,with_derivative=False):
  V=gm(t,xx)@A
  W=w[0]*np.diag(gm(t,t))-V**2@(w[0]-w[1:])
  if with_derivative:
   def dg(x,y):
    z=(x[...,None]*ww)[...,None,None]-(y[...,None]*ww)[...,None,None,:,:]
    return np.sum(-8*z/(4+z*z)**2*f*f[:,None,None]*ww[:,None,None],axis=(-3,-1))
   dV=dg(t,xx)@A
   dW=w[0]*2*np.diag(dg(t,t))-2*(dV*V)@(w[0]-w[1:])
   return W,dW
  return W
 return L,S,k,w,A,eval
def find7(a,b):
 def calc_z(z,final=False):
  xx=np.r_[a,z[:5],b];p=np.r_[z[5:],1-z[5:].sum()]
  L,S,k,w,A,E=calc7(xx,p)
  if final: return xx,p,L,S,k,w,A,E
  W,dW=E(xx,True)
  return np.r_[dW[1:-1]/40,W[:-1]-(L)]
 z=np.r_[a+(b-a)*np.array([14,38,63,91,113])/128,np.array([.09,.18,.16,.15,.15,.17])]
 for j in range(8):
  v=calc_z(z)
  H=np.array([(calc_z(z+delta)-calc_z(z-delta))/2e-5 for delta in np.eye(11)*1e-5]).T
  z-=np.linalg.solve(H,v)
  if np.linalg.norm(v)<1e-4:break
 return calc_z(z,True)

from pathlib import Path
import json
P10=10**20
def solution(n,l,r):
 xx,p,L,S,k,w,A,E=(find7 if n==7 else find)(1+l/128,1+r/128)
 T=L if n==7 else L+S
 h=np.sqrt(T/w[0])
 t=(1/k**.5)/L
 u=np.r_[0,1/k[1:]**.5/S] if n==8 else np.zeros(7)
 g=dict(interval=[l,r],count=n,nodes=[int(round((x-1)*128*10**6)) for x in xx],
  axes=[[int(round(a*10**8)) for a in row] for row in A.T],
  w=[int(round(a*P10)) for a in (w/w[0])],
  t=[int(a*10**8) for a in t],u=[int(a*10**8) for a in u],
  h=int(np.ceil(h*1.001*10**12)))
 print(n,l,r,round(T,4),round(h,9),round(T/1.001,4),flush=True)
 return g

def sleeves(l=39,r=89):
    xx=1+np.r_[np.linspace(0,l,25),np.linspace(r,128,25)]/128
    G=gm(xx,xx)
    p=np.ones(len(xx))/len(xx)
    for step in range(450):
        root=p**.5
        H=G*root
        k,U=np.linalg.eigh(root[:,None]*H)
        a=np.r_[sum(k[:-6]),k[-6:]]
        w=1/a**2
        V=(root[:,None]*U[:,-6:])/(k[-6:]**.5)
        W=w[0]*np.diag(G)-(G@V)**2@(w[0]-w[1:])
        p*=np.maximum(0,W)**.5;p/=sum(p)
    L=sum(1/a)**.5
    print("sleeves:",L*L/W.max()**.5)
    return dict(interval=[0,128],count=7,nodes=[int(round((x-1)*128*10**6)) for x in xx],
        axes=[[int(round(x*10**8)) for x in row] for row in V.T],
        w=[int(round(x*P10)) for x in (w/w[0])],
        t=[int(x*10**8) for x in ((1/a**.5)/L)],u=[0]*7,
        h=int(np.ceil(np.sqrt(W.max()/w[0])*1.025*10**12)))
if __name__=='__main__':
    print(solution(7,0,128))
    print(solution(7,0,92))
    print(sleeves())
