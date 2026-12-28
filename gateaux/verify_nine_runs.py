"""Replay the round-13 and supporting numerical certificates without writing.
Standard-library Python 3.10+.  This is not a formal proof assistant.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_global_gap import check
from verify_axis_bound import CHECKS as GLOBAL, interfaces

CURRENT=(
    'oriented_spline','small_projection','seam_bounds','eight_sites_rank_nine',
    'seam_windows','local_projections','retest_obstructions','projection_regression',
    'stationary_peak','stationary_neighborhood','weak_peak','verify_contacts',
    'merge_obstruction','null_merge','skew_splitting',
)
SUPPORT=(*GLOBAL,'insertion','mixed_projections','verify_two_windows')

if __name__=='__main__':
    interfaces()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check,(*SUPPORT,*CURRENT)):
            print('Matched:',name,flush=True)
    print('Supporting certificates:',len(SUPPORT),'round 13:',len(CURRENT))
    print('All matched. The nine-site nonzero-projection problem remains open.')
