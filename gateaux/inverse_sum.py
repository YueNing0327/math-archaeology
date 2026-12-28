"""Trace bound for R alone: the second Holder vector must be zero."""
from pathlib import Path
import sys,json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from spectral import check as spectral, require


def check():
    rows=json.loads((HERE/'inverse_sum.json').read_text(encoding='ascii'))
    intervals=[[0,128],[0,127],[1,128]]
    bounds=[]
    for g,window in zip(rows,intervals,strict=True):
        require(g['interval']==window and g['count']==8)
        require(g['u']==[0]*8)
        require(all(type(x)==int for k in ('nodes','t','u','w') for x in g[k]))
        require(type(g['h'])==int and all(type(x)==int for r in g['axes'] for x in r))
        bounds.append(spectral(g))
    whole=bounds[0]
    short=min(bounds[1:])
    require(whole>=952 and short>=978)
    print('R alone, any eight positions >=',whole)
    print('R alone, eight positions with D <= 126 >=',short)
    return whole,short


if __name__=='__main__':
    check()
