"""Replay local certificates. PowerShell 7 with Add-Type is used for two moving sites."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_global_gap import check

NAMES=('replace_two_anchors','moment_preserving','energy_budget','unbiased_deletion',
       'empty_ball','cap_bounds')
PREVIOUS=('replace_anchor','projection_regression','small_projection','oriented_spline','mass_angles')

if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name in pool.map(check,NAMES+PREVIOUS):
            print('Matched:',name,flush=True)
    print('Local checks:',len(NAMES),'selected earlier checks:',len(PREVIOUS))
    print('For the prior global bound use the separate round 14 runner.')
