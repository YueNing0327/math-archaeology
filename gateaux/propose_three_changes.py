"""Optional floating-point search for the three-change certificate.

Requires NumPy. No files are modified. With no arguments, compare the proposed
coefficients with the archived candidates. --vectors or --tree prints one JSON
document. Last digits and eigenvector signs can depend on the numerical library.
The separate exact verifier does not use this code.
"""
import argparse
from itertools import product
import json
import math
from pathlib import Path
import numpy as np

M = 128
DIM = 10
GOAL = .000787
SCALE = 10**15
ROOTS = 3
COL = np.array([1,4,16,32,80,160])
DEN = 3200000


def kernel(x,y,degree):
    modes = np.arange(1,19)
    weights = np.array([1/math.factorial(j) for j in modes])
    d = x[:,None,None,None]*modes[None,None,:,None] - y[None,:,None,None]*modes[None,None,None,:]
    v = 1/(1-.5j*d)
    terms = ((v**(degree+1))*(.5j*modes[None,None,:,None])**degree).real
    return np.einsum('ijkl,k,l->ij', terms*math.factorial(degree), weights, weights)


def basisfit(n=18,reg=1.e-8,alpha=.25,a=4):
    # Fit four normalized jets of (1+a*z^2)f_j - z^j by ridge regression.
    idx = np.rint(64*(1-np.cos(np.linspace(0,np.pi,n)))).astype(int)
    y = 1.+idx/128
    x = 1.+np.linspace(0,1,65)
    z = x-1.5
    G = kernel(y,y,0)
    B = np.linalg.inv(np.linalg.cholesky(G).T)
    K = [kernel(x,y,i)/math.factorial(i) for i in range(4)]
    F = np.concatenate([(K[i]*(1+a*z[:,None]**2)+
                         (2*a*z[:,None]*K[i-1] if i>0 else 0)+
                         (a*K[i-2] if i>1 else 0))*alpha**i for i in range(4)])@B
    C = np.vstack([np.column_stack([
        math.comb(j,i)*z**(j-i)*alpha**i if j>=i else np.zeros(len(z))
        for j in range(4)]) for i in range(4)])
    A = np.linalg.solve(F.T@F+reg*np.eye(n),F.T@C)
    return idx, B@A, A.T@A


def grid_basis():
    x = 1.+np.arange(M+1)/M
    g = np.zeros((len(x),len(x)))
    for a in range(1,17):
        for b in range(1,a+1):
            v = 4/(4+(a*x[:,None]-b*x[None,:])**2)/(math.factorial(a)*math.factorial(b))
            g += v if a==b else v+v.T
    w,Q = np.linalg.eigh(g)
    R = Q[:,w>1.e-13]*np.sqrt(w[w>1.e-13])
    B = Q[:,::-1][:,:DIM]/np.sqrt(w[::-1][:DIM])
    return B,R[:,::-1]


def cubic(i):
    if i==0:
        return [[18,0,0,0],[7,18,-9,2],[2,21,-6,1],[0,18,0,0]]
    if i==M-1:
        return [[0,0,18,0],[1,-6,21,2],[2,-9,18,7],[0,0,0,18]]
    return [[0,18,0,0],[-2,15,6,-1],[-1,6,15,-2],[0,0,18,0]]


def envelope(boxes,W):
    # Bounds on the four Bernstein controls of every cell.
    z = np.arange(M+1)/M-.5
    qmx = 1+4*np.maximum(z[:-1]**2,z[1:]**2)
    x1 = (boxes[:,np.arange(3),np.array(list(product([0,1],repeat=3)))]-64)/128
    a,b,c = x1.transpose(2,0,1)
    co = np.stack([-np.prod(x1,axis=2),a*b+a*c+b*c,-np.sum(x1,axis=2),np.ones_like(a)],axis=2)
    norms = np.max(np.sqrt(np.sum((co@W)*co,axis=2)),axis=1)
    rates = .95/(norms+.012)
    points = np.arange(M+1)
    d = np.maximum(0.,np.maximum(boxes[:,:,0,None]-points,points-boxes[:,:,1,None]))/M
    D = np.ones((len(boxes),M,1))
    for k in range(3):
        f = D*d[:,k,:-1,None]
        t = D*d[:,k,1:,None]
        D = np.pad(f,((0,0),(0,0),(0,1))) + np.pad(t,((0,0),(0,0),(1,0)))
    D /= qmx[None,:,None]*np.array([1.,3.,3.,1.])
    return (GOAL**2+2*GOAL*rates[:,None,None]*D).reshape(len(boxes),-1)


def weights(boxes,W,E,rem,steps=24):
    # Keep the best six-dimensional graph seen along weighted PCA iterates.
    A = envelope(boxes,W)-rem
    w = 1./A
    best = np.full(len(A),np.inf)
    params = np.empty((len(A),DIM-6,6))
    for _ in range(steps):
        H = E.T@(w[:,:,None]*E)
        _,P = np.linalg.eigh(H)
        norm = np.sum((E@P[:,:,:-6])**2,axis=2)
        ratio = norm/A
        err = np.max(ratio,axis=1)
        use = err<best
        J = P[use,:,-6:]
        params[use] = J[:,6:,:]@np.linalg.inv(J[:,:6,:])
        best[use] = err[use]
        w *= np.sqrt(ratio)/np.sqrt(err[:,None])
    return np.sqrt(best),params


def tree(W,X):
    controls = np.array([cubic(i) for i in range(M)])/18
    support = [max(0,min(i-1,M-3)) for i in range(M)]
    Xc = (controls@np.stack([X[i:i+4] for i in support])).reshape(-1,X.shape[1])
    E = Xc[:,:DIM]
    rem = np.sum(Xc[:,DIM:]**2,axis=1)
    book = []
    cohort = [(np.array([[0,M]]*ROOTS),book)]
    while cohort:
        boxes = np.stack([a for a,_ in cohort])
        batches = [weights(boxes[j:j+128],W,E,rem) for j in range(0,len(boxes),128)]
        vals,params = (np.concatenate(a) for a in zip(*batches))
        proceed = []
        for count,(box,path) in enumerate(cohort):
            if vals[count] < .989:
                path.extend(np.rint(params[count]*DEN/COL).astype(int).ravel().tolist())
                continue
            lengths = box[:,1]-box[:,0]
            middle = box.mean(axis=1)
            k = np.argmax(lengths*(1+.25*np.abs(middle-64.)/64.))
            if lengths[k]<2:
                raise ArithmeticError(("unresolved box",box,vals[count]))
            path.extend([int(k),[],[]])
            for side in [0,1]:
                child = box.copy()
                child[k,1-side] = int(middle[k])
                child[:,0] = np.maximum.accumulate(child[:,0])
                child[:,1] = np.minimum.accumulate(child[::-1,1])[::-1]
                proceed.append((child,path[1+side]))
        cohort = proceed
    return book


def scaled(matrix):
    return [[round(t*SCALE) for t in v] for v in matrix.T.tolist()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--vectors',action='store_true')
    group.add_argument('--tree',action='store_true')
    args = parser.parse_args()
    idx,U,W = basisfit()
    B,X = grid_basis()
    vectors = {"nodes":idx.tolist(),"separator":scaled(U),"basis":scaled(B)}
    if args.vectors:
        print(json.dumps(vectors,separators=(',',':')))
        return
    windows = tree(W,X)
    if args.tree:
        print(json.dumps(windows,separators=(',',':')))
        return
    for name, data in (("three_change_vectors.json",vectors),("three_change_windows.json",windows)):
        saved = json.loads(Path(__file__).with_name(name).read_text(encoding='ascii'))
        print(name, "same candidate" if saved == data else "different candidate")


if __name__ == "__main__":
    main()
