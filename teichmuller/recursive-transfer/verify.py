"""Reproduce the recursive-transfer certificates. Python 3.11+; no packages."""
from pathlib import Path
from fractions import Fraction as Q
from random import Random
import subprocess, sys, re
import cycles
import flow5

ROOT=Path(__file__).resolve().parent

def check(condition,message):
    if not condition:
        raise ArithmeticError(message)

def run(name):
    script=ROOT/f'verify_{name}.py'
    if name in ('chain','routing','paths'):
        source=(ROOT/(name+'.md')).read_text('utf8')
        snippets=re.findall('~~~python\n(.*?)~~~',source,re.S)
        check(script.read_text('utf8').strip()=='\n'.join(snippets).strip(),name+' script mismatch')
    data=subprocess.check_output([sys.executable,'-B',str(script)],cwd=ROOT,text=True)
    print(script.name)
    print(data.strip() or 'PASS', flush=True)

def graphs():
    seen=0
    sample=Random(209)
    for n in range(4,8):
        for i in range(12):
            q=cycles.example(n,'1/31','two')
            for _ in range(12):
                seq=sample.sample(range(n),sample.randrange(2,n+1))
                value=Q(sample.randrange(1,10),sample.randrange(1,9))
                for a,b in zip(seq,seq[1:]+seq[:1]):
                    q[a][b]+=value
            for k,(value,order) in enumerate(cycles.run(q)):
                check(value==cycles.test_face(q,k,True)[0],'order enumeration')
                if n==5:
                    cert=flow5.solve(q,k)
                    check(value==flow5.verify(cert),'LP and permutation disagree')
                seen+=1
    print('PASS: exact DP vs permutations on',seen,'normal choices; 60 also vs rational primal/dual LP')
    for mode in ('one','two','long'):
        for ep in ('1/14','1/13','1/10','1/5','11/50'):
            q=cycles.example(5,ep,mode)
            for k,(v,_) in enumerate(cycles.run(q)):
                exception=(mode=='one' and k==4 or mode=='two' and k>=3)
                check(v==(max(0,1-5*Q(ep)) if exception else 0),'uniform formula')
                paid=cycles.geometry_check(q,k,v)!='unresolved'
                check(paid==(not exception or Q(ep)>=Q(1,13)),'quarter boundary')
    q=flow5.example()
    for library,expected in (('all',Q(1,2)), (True,Q(13,25)), (False,Q(13,25))):
        obj=flow5.solve(q,4,library)
        check(flow5.verify(obj)==expected,'LP library')
        obj['uncovered']='0'
        try: flow5.verify(obj)
        except ValueError: pass
        else: raise ArithmeticError('tampered certificate was not rejected')
    print('PASS: floor 1/13, one/two exceptional normals, all/restricted columns and negative controls')

def main():
    check(__debug__,'please run without -O')
    for name in ('contact5','rooted','routing','rank_mid','rank_first','prefix','chain','overlap','paths','integer'):
        run(name)
    graphs()
    print('PASS: recursive-transfer scalar and graph checks. General 5D lower threshold not inferred.')

if __name__=='__main__': main()
