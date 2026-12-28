"""Round 20 certificate replay. Python 3.10+, standard library, no output files."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_global_gap import check

NEW = ('positive_rays', 'alternating_width', 'optimal_design', 'eight_point_cost',
       'rotating_center', 'rotated_bounds', 'face_prices', 'tail_accounting',
       'split_column', 'stronger_split', 'contact_neighborhoods')
EARLIER = ('uncentered_prices', 'two_root_test', 'residual_price', 'mass_angles',
           'projection_regression', 'small_projection', 'verify_sleeves', 'spectral_faces')

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check, NEW+EARLIER):
            print('Matched:', name, flush=True)
    print('Replay:', len(NEW), 'new and', len(EARLIER), 'earlier certificates.')
    print('For maximizing weights only (x1e6): P0 1550, P>=P0 1568, I 1491.')
    print('Nine alternating sites: P>=P0 1216, I 1138.')
    print('The global 0.001 question remains open.')
