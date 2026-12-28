"""Replay the seven standard-library certificates for the global 0.001230 bound.

This is a runner and a discrete interface check, not a formal proof assistant.
Run with python -I -B -X utf8 verify_global_gap.py. No files are written.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from empty_intervals import START, SHORT, GAP, TARGET, universe
from verify_local_maps import GOAL, E, required, FULL, W
from verify_secants import adjacent, require

CHECKS=('spectral','spectral_faces','verify_sleeves','verify_anchors',
        'projected_bound','verify_local_maps','empty_intervals')


def check(name):
    path=HERE/(name+'.py')
    result=subprocess.run([sys.executable,'-I','-B','-OO','-X','utf8',str(path)],
                          cwd=HERE,capture_output=True,text=True,encoding='utf-8')
    if result.returncode:
        raise RuntimeError(name+': '+result.stdout+'\n'+result.stderr)
    reference=path.with_suffix('.txt').read_text(encoding='utf-8-sig')
    require(reference.splitlines()==result.stdout.splitlines())
    return name


def interfaces():
    require(FULL==(0,8,24,43,63,84,103,120,128) and W==adjacent(9))
    require((START,SHORT,GAP)==(100,78,20))
    require(E==Q(617,10**6) and TARGET==Q(1220,10**6) and GOAL==Q(1230,10**6))
    whole,left,right=required(START,SHORT)
    patterns=universe()
    small=large=0
    for i in range(128):
        for j in range(i,128):
            if j-i<START:
                first=min(i,128-START)
                require((1<<(first+START))-(1<<first) in whole)
                require(first<=i<=j<first+START)
                small+=1
                continue
            # One outlier at either end: all remaining cells lie in 78 cells.
            require(((1<<i)|((1<<(j+1))-(1<<(j+1-SHORT)))) in left)
            require((((1<<(i+SHORT))-(1<<i))|(1<<j)) in right)
            # Otherwise the second cell is <= j-78 and penultimate >= i+78.
            # Half-open cells give t1 < i+1 and t_last >= j.
            require(j-i-1>=99 and j-SHORT+1<=50 and i+SHORT>=78)
            for r in (0,1):
                for s in (0,1):
                    require((i,j,r,s) in patterns)
            large+=1
    require(small+large==8256 and large==406 and len(patterns)==4*large)
    print('Endpoint cell pairs:',small,'short,',large,'long; all interfaces passed.')


if __name__=='__main__':
    interfaces()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check,CHECKS):
            print('Replay matched:',name,flush=True)
    print('All seven certificates matched. Global bound: Delta_7 <= 0.001230.')
