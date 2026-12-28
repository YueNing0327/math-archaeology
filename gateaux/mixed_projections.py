"""Uniform mixed rank-six bound. Integer verification; no eigensolver needed."""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt

HOME = Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from alternating import M, D, T, ERR, gram, require, decimal, REST, dot, cubic_rows

S = 10**14
PREC = 10**16
require(M==128 and D==10**38 and ERR*D<T)


def main():
    grid = [[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
    nodes,series=json.loads((HOME/'mixed_projections.json').read_text(encoding='ascii'))
    require(len(nodes)==15 and all(type(i)==int and 0<=i<=M for i in nodes))
    require(len(series)==32)
    total=0
    spaces=[]
    for weight,C in series:
        require(type(weight)==int and weight>0 and len(C)==6)
        require(all(len(row)==len(nodes) and all(type(x)==int for x in row) for row in C))
        total+=weight
        spaces.append((weight,C))
    largest=0
    for i in range(M):
        start=max(0,min(M-3,i-1))
        idx=list(range(start,start+4))+nodes
        G=[[grid[a][b] for b in idx] for a in idx]
        for c in cubic_rows(i-start):
            y=[dot(c,row[:4]) for row in G[4:]]
            accum=0
            for weight,C in spaces:
                coeff=[dot(row,y) for row in C]
                u=[x*S*S*D for x in c]+[-dot(coeff,column) for column in zip(*C)]
                num=dot(u,[dot(row,u) for row in G])+2*sum(map(abs,u))**2
                require(num>=0)
                rounded=isqrt(num*PREC**2//(D*(18*S*S*D)**2))+1
                accum+=weight*rounded
            largest=max(largest,accum)
    bound=Q(largest,PREC*total)+REST
    level=Q(1,1000)
    threshold=(bound**2-level**2)/(2*level)
    print('Spaces:',len(spaces),'grid polynomial controls:',4*M)
    print('Mixed residual upper:',decimal(bound,True))
    print('Sufficient B for 0.001:',decimal(threshold,True))
    require(bound<=Q(2659247111,10**12) and threshold<=Q(3035797598,10**12))


if __name__=='__main__':
    main()
