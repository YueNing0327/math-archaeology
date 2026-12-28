"""Affine inradii: 7- and 8-eigenvalue windows. Python 3.10+."""
from fractions import Fraction as Q
from math import isqrt
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from spectral import axis_vectors,uniform,F,P,K,M,sample,require
require((F,P,K,M)==(10**12,10**20,10**6,128))

def rank(row):
    n=len(row['w'])
    return n,sum(isqrt(x*10**10) for x in row['w'])//row['h']
def check(row):
    n= row['count']
    l,r=row['interval']
    require(type(l)==type(r)==int)
    x=row['nodes']
    require(type(n)==int and n in (7,8) and len(x)==n and
            all(type(t)==int and 0<=t<=K*M for t in x))
    require(all(len(a)==n and all(type(i)==int for i in a) for a in row['axes']))
    V=axis_vectors(row['axes'],[[sample(i,j) for i in x] for j in x])
    h,depth=uniform(row,V)
    require(type(row['h'])==int and row['h']==h*F)
    m=rank(row)[1]
    return n,l,r,m,depth

def read(name):
    return json.loads((HERE/(name+'.json')).read_text('utf8'))

def windows():
    new=read('inradius_windows')
    require(len(new)==27 and all(g['count']==7 for g in new))
    old=[g for g in read('spectral') if g['count']==8]+read('angle_windows')
    whole=read('sleeve_windows')[0]
    require(whole['slices']==[[0,128]])
    return new+old+[dict(whole,interval=[0,128],count=7)]

SPECTRA=[
 (100,851852,2071659),(104,746976,1775199),(109,639272,1482578),
 (112,585225,1339158),(117,524123,1176231),(120,497649,1105200),
 (124,451422,981760),(126,441097,954712),(128,431205,929015)]

# 1000 times the length: use exact fractions throughout.
def gap(r):
    return min([Q(591114,10**6)]+[Q(a,10**6)+Q(k,1000)*r for a,k in
       [(252418,224),(256985,215),(280285,174),(348108,89),
        (397652,45),(465883,12),(536894,1)]])

def threshold(f7,f8):
    v=Q(10**12,f7*f7)+Q(10**12,f8*f8)
    # gap(r) is nondecreasing, bounded by .591114 and .224-Lipschitz.
    def ok(k):
        r=Q(k,10**6)
        return v+gap(r)**2<=1+2*r
    lo,hi=-1,4000000
    require(ok(hi))
    while hi>lo+1:
        mid=(lo+hi)//2
        if ok(mid): hi=mid
        else: lo=mid
    require(ok(hi))
    return hi

def table(extra=0):
    for diameter,f7,f8 in SPECTRA:
        f=max(f7,extra)
        print('diameter',diameter,'denominator x1000',f,'F8 x1000',f8,
              'r sufficient x1e9',threshold(f,f8))

def main():
    rows=[]
    for j,g in enumerate(windows()):
        row=check(g)
        rows.append(row)
        print('window',j,*row,flush=True)
    for d,f7,f8 in SPECTRA:
        for k in range(128):
            for n,u in ((7,f7),(8,f8)):
                require(any(t==n and l<=k and h>=min(k+d+1,128) and a>=u
                            for t,l,h,a,_ in rows))
    require(len(rows)==72)
    print('Spectral windows only')
    table()
    require(threshold(431205,929015)<=2894000)
    print('With independent 8-site squared cost bound 1/470^2')
    table(470000)
    require(threshold(470000,929015)<=2470000)

if __name__=='__main__':
    main()
