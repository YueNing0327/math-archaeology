"""Rational enclosures for the six terms in the non-attainment argument."""
import json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'halfupper'))
from verify import I,D,box,verify,require
data=json.loads((base/'halfupper/root.json').read_bytes())
verify(data)
r=box(data['radius']).h
a,b,c,t,u,v,w,z=[box(s)+I(-r,r) for s in data['center']]
def J(x):return (x+1).sqrt()-x.sqrt()
def deriv(x):return (1/(x+1).sqrt()-1/x.sqrt())/2
T=J(u)-1-u*deriv(u)
U=deriv(v+1)-deriv(v)-2*T
V=J(v+1)-J(v)-deriv(u)-(2*v+1)*T
q=V/U
require(U.l>0 and q.l>0,'division')
k=2*v+1-2*q
terms=[k,(1/u.sqrt()+k*u.sqrt())/2,-(1+k*(u+2))/(2*(u+1).sqrt())]
terms.extend(m*(x.sqrt()-q/(2*x.sqrt())) for m,x in [(1,v),(-2,v+1),(1,v+2)])
rounded=[-9658,1196,9173,-2358,1778,-130]
for val,integer in zip(terms,rounded):
    require((1000*val-integer).magnitude()<D,'rounding')
require(sum(terms).l<=0<=sum(terms).h,'identity')
def partial(values,i):return sum(x for j,x in enumerate(values) if i&(1<<j))
smallest=min(abs(partial(rounded,i)) for i in range(1,63))
require(smallest>6,'subset')
for i in range(1,63):
    s=partial(terms,i)
    require(s.l*100>13*D or s.h*100< -13*D,'subset separation')
directions=[(J(u)-1)/u,J(v+1)-J(v),(J(w)-J(z))/(w-z)]
require(directions[0].h<directions[2].l and directions[2].h<directions[1].l,'positive supports')
print(json.dumps(dict(U=U.report(),V=V.report(),q=q.report(),
    rounded_times_1000=rounded,min_abs_rounded_proper_sum=smallest,
    strict_abs_proper_sum_lower_bound='13/100',proper_nonempty=62,all_three_needed=True),indent=2))
