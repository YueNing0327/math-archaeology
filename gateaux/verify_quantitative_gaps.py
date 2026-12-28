"""Round 18 arithmetic replay. Run only in this project, Python 3.10+."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_global_gap import check

NEW = ('minor_pairs', 'strict_variance', 'quantitative_rigidity', 'one_sided_price',
       'residual_price', 'projected_trace', 'empty_ellipsoid')
EARLIER = ('double_energy', 'projection_regression', 'verify_sleeves', 'eight_site_variance',
           'mass_angles', 'small_projection')

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check, NEW+EARLIER):
            print('Matched:', name, flush=True)
    print('Replay:', len(NEW), 'new files and', len(EARLIER), 'earlier files.')
    print('The maximizing-weight test does not prove the global 0.001 target.')
