"""Round 19 certificate replay. Python 3.10+, standard library, no output files."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_global_gap import check

NEW = ('uncentered_prices', 'eight_column_barrier', 'two_root_test', 'shifted_ball', 'spectral_tail',
       'translated_bound', 'projective_support')
EARLIER = ('residual_price', 'double_energy', 'projection_regression', 'verify_secants',
           'mass_angles', 'small_projection')

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check, NEW+EARLIER):
            print('Matched:', name, flush=True)
    print('Replay:', len(NEW), 'new and', len(EARLIER), 'earlier certificates.')
    print('Cutoffs for maximizing weights only: projection 1570, actual 1495 / 1e6.')
    print('The global 0.001 question remains open.')
