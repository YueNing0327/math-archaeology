"""Reproduce the unit-model global bound, not the optional side results.
Integer/rational checks, Python 3.10+. No network or third-party packages.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_global_gap import check
from four_bands import LIMIT, START, SHORT, BANDS, universe, require
from verify_local_maps import FULL, W, E
from verify_secants import adjacent

CHECKS=('four_bands','single_outlier','weighted_angles',
        'short_mixture','verify_anchors','verify_sleeves','spectral','spectral_faces')


def interfaces():
    require(FULL==(0,8,24,43,63,84,103,120,128) and W==adjacent(9))
    require(E==Q(617,10**6) and LIMIT==Q(1120,10**6))
    require((START,SHORT,BANDS)==(97,76,(0,13,21,30,52)))
    require(E<Q(1,1000)<LIMIT)
    expected=set()
    whole=long=0
    for i in range(128):
        for j in range(i,128):
            if j-i<97:
                start=min(i,31)
                require(0<=start<=31 and start<=i<=j<start+97)
                whole+=1
                continue
            long+=1
            # If either tail after dropping the opposite endpoint has
            # gap <76, the stronger outlier certificate for <78 applies.
            # Otherwise t_2 < j-76+1, t_{n-1} >= i+76, t_1<i+1.
            require(j-i-1>=96 and j-76+1<=52 and i+76>=76)
            # Recover every possible second / penultimate cell independently.
            reach=j-i-76
            bands=set()
            for v in range(reach+1):
                a,b=next((l,h) for l,h in zip(BANDS,BANDS[1:]) if l<=v<h)
                top=min(b,reach+1)
                require(a<=v<v+1<=top)
                bands.add((a,top))
            expected.update((i,j,*x,*y) for x in bands for y in bands)
    require(long==496 and whole+long==8256 and expected==universe() and len(expected)==6235)
    print('Endpoint pairs:',whole,'short,',long,'long. Nine-site band boxes:',len(expected))


if __name__=='__main__':
    interfaces()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check,CHECKS):
            print('Certificate matched:',name,flush=True)
    print('All eight certificates matched. Delta_7 <= 0.001120.')
