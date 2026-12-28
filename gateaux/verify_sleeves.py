"""Trace windows for F7 and seven-column faces. Python 3.10+, stdlib.

Inputs are fixed rational proposals. No optimization in the proof.
The same six axes must be used on both sleeves of a given union.
"""
from pathlib import Path
import json
import sys
from math import isqrt

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from spectral import axis_vectors, uniform, sample, require, P, K, M, F

require((P,K,M,F)==(10**20,10**6,128,10**12))


def check(row):
    nodes,axes,w,h = (row[k] for k in ('nodes','axes','w','h'))
    spans = row['slices']
    require(7<=len(nodes)<=129 and len(set(nodes))==len(nodes))
    require(all(type(x)==int and 0<=x<=M*K for x in nodes))
    require(len(axes)==6 and all(len(a)==len(nodes) and
                                all(type(x)==int for x in a) for a in axes))
    require(type(h)==int and h>0 and len(w)==7 and all(type(x)==int for x in w))
    require(len(spans) in (1,2) and all(len(s)==2 and all(type(x)==int for x in s)
                                        and 0<=s[0]<s[1]<=M for s in spans))
    gram=[[sample(i,j) for j in nodes] for i in nodes]
    basis=axis_vectors(axes,gram)
    depth=0
    for span in spans:
        # The valid weights, the PSD subtraction and h are checked inside uniform.
        packet=dict(interval=span,count=7,nodes=nodes,w=w,h=h)
        value,d=uniform(packet,basis)
        require(value*F==h)
        depth=max(depth,d)
    # Each root is rounded down after scaling by 10^15.
    numerator=sum(isqrt(x*10**10) for x in w)
    milli=numerator//h
    print(' + '.join(f'[{l},{r}]' for l,r in spans),
          'depth',depth,'lower >=',f'{milli//1000}.{milli%1000:03d}',flush=True)
    return milli


def main():
    source=json.loads((HERE/'sleeve_windows.json').read_text(encoding='utf8'))
    old=json.loads((HERE/'spectral.json').read_text(encoding='utf8'))
    for item in old:
        if item['count']==7 and item['interval'][1]-item['interval'][0]==98:
            source.append(dict(item,slices=[item['interval']]))
    singles={}
    doubles={}
    for row in source:
        score=check(row)
        spans=row['slices']
        if len(spans)==1:
            key=tuple(spans[0])
            require(key not in singles)
            singles[key]=score
        else:
            (l,a),(b,r)=spans
            require(l==0 and r==128 and b==128-a and 0<a<64 and a not in doubles)
            doubles[a]=score
    require(singles[0,128]>=431000)
    require(doubles[42]>=605000 and doubles[39]>=694000)
    print('Full interval: F7 >= 431.')
    print('Two sleeves [0,42] U [86,128]: F7 >= 605.')
    print('Two sleeves [0,39] U [89,128]: F7 >= 694.')
    for width,want in [(93,1230),(96,1054)]:
        # A start point in [k,k+1] and span at most width
        # give a subset of [k,min(128,k+1+width)].
        proved=min(max(z for (l,r),z in singles.items()
                       if l<=k and r>=min(128,k+1+width)) for k in range(128))
        require(proved>=1000*want)
        print('Span <=',width,'/128: seven-node R and eight-node F7 >=',str(want)+'.')


if __name__=='__main__':
    main()
