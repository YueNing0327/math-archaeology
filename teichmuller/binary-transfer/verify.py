"""Run the exact arithmetic checks packaged with the binary-transfer notes."""
from pathlib import Path
import subprocess
import sys
from fractions import Fraction as Q

here=Path(__file__).resolve().parent
if not (2*Q(121,141)**2)**131 <= Q(141,10)**20:
    raise ArithmeticError('angular maximum')
if not 3**3*Q(1,16)>(1+Q(3,16))**3 or not (Q(151,30))**3 <= 16**2:
    raise ArithmeticError('open chain')
for label in ('scalar','cycle','bad','four','product'):
    print('verify_'+label+'.py',flush=True)
    subprocess.run([sys.executable,'-B',str(here/('verify_'+label+'.py'))],cwd=here,check=True)
print('All binary-transfer checks passed.')
