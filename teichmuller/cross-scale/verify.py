"""Check the computer-assisted parts of the 4D argument (Python 3.11+).

Run python -B verify.py in the cross-scale directory. No network or additional
packages are required. This is not a formalization of the geometric proof.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
import subprocess
from verify_contact import main as contact, test_value

ROOT=Path(__file__).resolve().parent

def ensure(cond,reason):
    if not cond: raise ArithmeticError(reason)

def check_geometry():
    p=Q(131,10)
    g=1-1/p
    c=Q(71,100)
    ensure(((p-1)/((p+1)*c))**131 < (p+1)**10,"max K")
    ensure((g-(1-c)/c)**2 < Q(19,100)*2*c, "low missing-position bound")
    ensure(Q(19,100)+g-Q(3,10) < Q(85,100),"low angular margin")
    ensure(2*c*Q(83,100)**2 <= 1, "slope of F")
    ensure(Q(37,27)**2 < 2, "tail term")
    ensure(test_value(Q(33,400),Q('13.08'))[1]<0, "strict witness at 13.08")
    print("PASS: geometric constants, cap on K, low holes, tail, and strict 13.08 test at 33/400.")

def replay(name):
    path=(ROOT/name).resolve()
    data=subprocess.check_output([sys.executable,'-B',str(path)],cwd=path.parent,text=True)
    print(name)
    print(data.strip())

if __name__=='__main__':
    check_geometry()
    replay('verify_high.py')
    replay('../binary-transfer/verify_scalar.py')
    contact()
    print('Auxiliary checks not needed for the general triangle theorem:')
    replay('search/verify_grid.py')
    replay('geometry_check.py')
    print('PASS: exact 4D numerical certificates. Geometric steps: theorem.md and min-coordinate.md.')
