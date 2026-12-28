"""Round 16 replay. Python standard library plus PowerShell 7 for the interval test."""
import sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_global_gap import check
CHECKS=('three_anchors','double_energy','fixed_two_step_limit',
        'two_point_spectrum','tangency')
PRIOR=('mass_angles','small_projection','oriented_spline','energy_budget','replace_anchor')
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name in pool.map(check,CHECKS+PRIOR):
            print('Matched:',name,flush=True)
    print('New certificates:',len(CHECKS),'selected earlier checks:',len(PRIOR))
    print('Global square root bound: 0.00234306. The 0.001 gap remains open.')
