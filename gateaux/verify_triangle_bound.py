"""Recheck the global strong W bound. No network or third-party packages."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_global_gap import check
from refined_triangle import Q,require,LIMIT,FULL,W,cases
from mass_angles import BINS
from verify_local_maps import E, FULL as old_anchors, W as old_W

OLD=('weighted_angles','short_mixture','single_outlier','verify_anchors',
     'verify_sleeves','spectral','spectral_faces','eight_sites_rank_nine','projection_regression','seam_windows','verify_two_windows','oriented_spline','quadratic_clustering')
NEW=('refined_triangle','mass_angles','indefinite_gram','verify_dense_windows',
     'refined_spectra','asymmetric_sleeves','inradius','eight_site_variance')
EXTRA=('narrow_band','nine_columns','replace_anchor','tangent_screen','inverse_sum','inner_triangle')


def interfaces():
    require(FULL==old_anchors==(0,8,24,43,63,84,103,120,128))
    require(W==old_W==[[int(i==j or i+1==j) for j in range(9)] for i in range(8)])
    require(E==Q(617,10**6) and E<Q(1,1000)<LIMIT==Q(1050,10**6))
    require(BINS[0][0]==96 and BINS[-1][1]==128)
    c=cases()
    total=0
    for i in range(128):
        for j in range(i+97,128):
            require(j-i-1>=96 and j+1-82<=52 and i+82>=76)
            for m in range(i,j-81):
                for n in range(i+82,j+1):
                    require(i<=m<n<=j and (i,j,m,n) in c)
                    total+=1
    require(total==len(c)==362576)
    print('Common W, eight-site aperture and nine-site coverage:',total,'long cases')


if __name__=='__main__':
    interfaces()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(check,(*NEW,*OLD,*EXTRA)):
            print('Matched:',name,flush=True)
    print('Verified archives:',len(NEW)+len(EXTRA),'new and',len(OLD),'prior.')
    print('Strong W charge and global bound: Delta_7 <= 0.001050.')
