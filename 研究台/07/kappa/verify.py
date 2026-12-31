# 2027-01-01: adapt the preceding-volume path to the 06/07 archive layout only.
"""A strict tail-only competitor with all seven required local jet values.

Uses the previous volume's interval arithmetic, not its example or optimizer.
Python 3.10+, standard library only. Run with -I -B.
"""
import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT=Path(__file__).resolve().parent


def verify(folder):
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(folder.resolve()))
    import upper as cert
    cert.check(Path(cert.__file__).resolve()==(folder/'upper.py').resolve(),'unexpected upper module')
    cert.check(Path(sys.modules['lower'].__file__).resolve()==(folder/'lower.py').resolve(),
               'unexpected lower module')
    h=F(3,10)
    K=5
    c=F(1,4)
    U=2*K*K*h
    L=cert.PI*cert.PI*(U/h)
    roots=[h*i*i/U for i in range(1,K+1)]
    cert.check(U==15 and cert.unit==10**78,'normalization')
    cert.check(cert.PI.r**2<4*h*cert.S**2*F('2.868')**2,'type')
    A=cert.arm(h,K,c,[],U)
    # Using 1/2 instead of the actual 1/4 in the tail safety test yields
    # (p-m)^2 <= ((1/4)^2+1-(1/2)^2)(u-d)^2 = 13/16 (u-d)^2.
    tail=cert.tail(A,roots,U,F(1,2),L)
    p=cert.proxy(A,roots,U,c,L)
    lo=p[:];lo[0]-=16*cert.unit+cert.unit//100;lo[1]+=int(U*cert.unit)
    hi=[-x for x in p];hi[0]+=9*cert.unit-cert.unit//100;hi[1]+=int(U*cert.unit)
    left=cert.positive(lo,4/U,label='tail_low')
    right=cert.positive(hi,4/U,label='tail_high')
    return {'h':str(h),'K':K,'carrier':str(c),'U':int(U),
            'half_type_strict_upper':'2.868','compact_lower_subintervals':left,
            'compact_upper_subintervals':right,'compact_proxy_margin':'1/100',
            'infinite_tail_positive_coefficients':tail,'squared_ratio_upper_after_U':'13/16',
            'conditions_verified':'prescribed seven data by construction; strict tail only'}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prior',type=Path,default=ROOT.parent.parent/'06/kappa')
    args=parser.parse_args()
    print(json.dumps(verify(args.prior),indent=2))
