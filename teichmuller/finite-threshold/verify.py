"""Check the finite-dimensional certificates and the interactive samples.
Run python -B verify.py in this directory. Standard library (3.9+).
The optional floating-point search is separate from the proof.
"""
from fractions import Fraction as Q
from math import factorial,comb
from pathlib import Path
import sys
import subprocess
import re

root = Path(__file__).resolve().parent

def require(cond, why):
    if not cond:
        raise ArithmeticError(why)


def replay(filename,*args,show=True):
    script=(root/filename).resolve()
    result=subprocess.run([sys.executable,'-B',str(script),*map(str,args)],
                          cwd=script.parent,stdout=subprocess.PIPE,text=True,check=True)
    if show:
        print(script.name,*args)
        print(result.stdout.strip())
    return result.stdout


def main():
    v=Q("0.195")
    k=Q("2.72")
    require((1-v)/(6*v)<Q("0.69"), "switch to the gap price")
    require(sum(Q(1,factorial(j)) for j in range(10))+Q(2,factorial(10))<k,"e upper")
    require(-4*k*(1-k*v)+Q("4.25")<0,"derivative sign")
    margin=2*(1-k*v)**2-(1-v)/5-Q("0.81")*(1-v)**5
    require(margin>Q(".006"),"normal correction")
    # h_p <= (3/2) log(1/v) for p<=5.1: power coefficients after division by 1-v
    a=[Q(3,2*j)-Q(41,51)*((j<=5)+Q(int(j==5),10)) for j in range(1,11)]
    b=[sum(a[j]*Q(comb(i,j),comb(9,j)) for j in range(i+1)) for i in range(10)]
    require(min(b)==Q(1129,25704),"degree-nine certificate")
    print('Normal margin:', margin,'entropy Bernstein minimum:',min(b))
    replay('../wall-prices/structure_checks.py')
    replay('ramp_constants.py')
    replay('ramp_constants.py','--refine',2)
    code=(root/'finite-rows.md').read_text('utf-8').split('~~~python')[1].split('~~~')[0].strip()
    require(code in (root/'row_constants.py').read_text('utf-8'),'row proof and script differ')
    require(replay('row_constants.py').strip()=='79 3432 10','row certificate output')
    h=(root/'rates.html').read_text('utf-8')
    require('const LOWER_DENOMINATOR=10000;' in h,'lower bound displayed')
    expected=re.findall(r'\[(\d+),(\d+)n,(\d+)n\]',h)
    require(len(expected)==30,"number of sample dimensions")
    out=replay('../high-limit/rect_limit.py',*[n for n,_,_ in expected],show=False)
    print(out.splitlines()[0])
    observed=re.findall(r'n (\d+) R_n ([\d.]+) ([\d.]+) cover',out)
    require(len(observed)==len(expected),"wrong number of samples")
    for row,sample in zip(observed,expected):
        n,l,u=row
        require((n,str(int(Q(l)*10**12)),str(int(Q(u)*10**12)))==sample,'bad chart value '+n)
        if n=='4':
            print('R4',l,u)
            require(Q("5.0749425176690577")+Q(1,30000)>Q("5.07497585100"),'n=4 lower')
    print('PASS: 30 chart enclosures and finite-interval certificates. Analytic steps in rate.md and ramp-slack.md.')


if __name__=="__main__":
    main()
