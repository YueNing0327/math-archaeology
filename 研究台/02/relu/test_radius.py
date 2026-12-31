"""Independent all-radius checks, counterexamples, dense crossing and input tests."""
from pathlib import Path
import sys,json,copy,itertools,random
from fractions import Fraction as Q
from collections import Counter
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import radius,independent

def need(b):
    if not b:raise ValueError('regression')
def reject(fn):
    try:fn()
    except ValueError:return
    raise RuntimeError('failed to reject')

def query(net):
    return radius.solve(net,['0','1/7','1/2',1,'5/2',100,101],[0,1,'5/2',6,200])

def main():
    report={};tot=Counter();cases=Counter()
    def validate(key,d,compare=False):
        a=query(d)
        b=independent.verify(d,a)
        cases[key]+=1
        for k in ('patterns','vertices','segments'):tot[k]+=b[k]
        if compare:
            other=radius.solve(d,dense=True)
            independent.verify(d,other)
            for k in ('slope','bounded','global_error','exact'):
                need(a[k]==other[k])
            tot['dense_cross_checks']+=1
        return a,b
    for f in sorted((ROOT/'examples').glob('*.json')):
        doc=json.loads(f.read_bytes())
        a,b=validate('examples',doc,True)
        report[f.stem]=dict(**b,slope=a['slope'],global_error=a['global_error'],
            gates=[g.get('last',g['range']) for g in a['tolerances']])
    need(report['late']['gates']==['100','101','205/2','106','300'])
    need(report['biased']['global_error']=='3')
    need(report['exact']['global_error']=='0')
    need(report['knife']['gates'][0]=='1/4')
    knife=json.loads((ROOT/'examples/knife.json').read_bytes())
    a=query(knife)
    for edit in ('slope','input','coverage','wrong_tolerance','status','infinity'):
        b=copy.deepcopy(a)
        if edit=='slope':b['curve'][-1]['slope']='1'
        elif edit=='input':b['curve'][1]['x0']=['5']
        elif edit=='coverage':b['curve'][0]['start']='1'
        elif edit=='wrong_tolerance':b['tolerances'][0]['range']='all'
        elif edit=='infinity':b['curve'][-1]['stop']='300'
        elif edit=='status':b['bounded']=False
        reject(lambda:independent.verify(knife,b))
    for values in itertools.product((-1,0,1),repeat=6):
        w,u,v,a,b,c=values
        d=dict(inputs=1,W=[[w]],a=[a],U=[[u]],b=[b],v=[v],c=c)
        validate('ternary_1_1_1',d,True)
    for values in itertools.product((-1,0,1),repeat=7):
        w,x,u,v,a,b,c=values
        d=dict(inputs=2,W=[[w,x]],a=[a],U=[[u]],b=[b],v=[v],c=c)
        validate('ternary_2_1_1',d)
    rng=random.Random(20261231)
    for n,p,q,count in [(1,3,2,20),(2,2,2,40),(3,1,1,8),(3,2,1,7),(3,0,0,1),(2,0,3,3),(2,3,0,3)]:
        def number():return str(Q(rng.randrange(-8,9),rng.randrange(1,6)))
        def vector(s):return [number() for _ in range(s)]
        for _ in range(count):
            d=dict(inputs=n,W=[vector(n) for _ in range(p)],U=[vector(p) for _ in range(q)],a=vector(p),b=vector(q),v=vector(q),c=number())
            validate('rational',d,n<=2)
    bad=[dict(knife,inputs=2),dict(knife,a=[]),dict(knife,c=0.3),dict(knife,c=True),dict(knife,c='1/0'),dict(knife,inputs=0)]
    for d in bad:reject(lambda:radius.solve(d))
    reject(lambda:radius.solve(knife,[-1]));reject(lambda:radius.solve(knife,(),[-1]))
    reject(lambda:radius.solve(knife,limit=1));reject(lambda:independent.verify(knife,query(knife),limit=1))
    return dict(cases=cases,total=sum(cases.values()),coverage=tot,
                rejected_inputs=10,rejected_tampering=6,examples=report)
if __name__=='__main__':
    print(json.dumps(main(),indent=2))
