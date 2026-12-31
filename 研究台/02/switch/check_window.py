"""Enumerate all positive quotas for short one-direction chains; verify the inverse budget rule."""
from pathlib import Path
from itertools import product
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
import observe,window
def require(b):
    if not b:raise ValueError('check failed')
def main():
    thresholds=cases=0
    for m in range(2,8):
        for h in range(1,30):
            opts=[window.window(h,m,D) for D in range(m+1,m+h+2)];count=min(u['changes'] for u in opts)
            for d in range(0,h+1):
                for b in range(0,h+1):
                    choices=[u['tickets'] for u in opts if u['changes']<=d and u['slack']<=b]
                    best=window.minimum(h,m,d,b)
                    require(best['feasible']==bool(choices))
                    if choices:require(min(choices)==best['min_tickets'])
                    thresholds+=1
    for h in range(1,9):
        for q in range(1,7):
            # Letter A can have 1..q+1 tickets. No observation depends on how
            # the other tickets are split. Price adjacent changes directly.
            costs={i:0 for i in range(1,q+2)}
            for j in range(h+1):
                costs={i:min(v+int(i!=k) for k,v in costs.items()) for i in range(1,q+2) if i!=1+j%(q+1)}
            expected=min(costs.values())
            for m in (2,3):
                a=observe.analyze(window.tight_slack(h,m,m+q),tickets=m+q)
                require(expected==h//q==a['least_changes']==a['changes_at_fastest'])
                require(a['effective_hidden']==h and a['fastest']['length']==h+1 and all(a['checks'].values()))
                cases+=1
    print(json.dumps(dict(inverse=thresholds,positive_chains=cases),indent=2))
if __name__=='__main__':main()
