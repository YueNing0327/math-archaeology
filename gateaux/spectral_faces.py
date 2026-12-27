"""The same trace test for an arbitrary seven-point face of an eight-tuple."""
from pathlib import Path
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from spectral import check,require

def main():
    data=json.loads((HERE/'spectral_faces.json').read_text(encoding='utf8'))
    bounds=[]
    for g in data:
        require(g['count']==7)
        bounds.append((*g['interval'],check(g)))
    for start in range(128):
        require(any(l<=start and r>=min(128,start+79) and h>=2078
                    for l,r,h in bounds))
    print('Any seven-node subset with span <= 78/128:')
    print('sum sqrt(diag inverse of face Gram) >= 2078;')
    print('the original eight-node gap <= 2/2078 = 1/1039.')

if __name__=='__main__':
    main()
