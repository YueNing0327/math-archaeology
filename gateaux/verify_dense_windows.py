"""Dense rank-eight spectral windows, Python 3.10+ standard library."""
from pathlib import Path
import sys,json,io,contextlib

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from spectral import check, require


GOALS={110:2460,114:2152,116:2018,118:1896,120:1784,122:1681,124:1588,125:1545}


def certificates():
    rows=json.loads((HERE/'dense_windows.json').read_text(encoding='ascii'))
    scores={}
    for row in rows:
        require(row['count']==8)
        key=tuple(row['interval'])
        require(key not in scores)
        with contextlib.redirect_stdout(io.StringIO()):
            scores[key]=check(row)
    require(len(scores)==sum(128-d for d in GOALS))
    for d,bound in GOALS.items():
        # For actual min point t use a = min(floor(t),127-d).
        values=[scores[a,a+d+1] for a in range(128-d)]
        require(min(values)>=bound)
        print('D <=',d,'width',d+1,'windows',len(values),'F8 >=',min(values),
              'at a =',values.index(min(values)),flush=True)
    print('Verified all',len(scores),'continuous eight-dimensional windows.')
    return scores


if __name__=='__main__':
    certificates()
