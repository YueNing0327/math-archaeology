"""Counterexample search on exact face prices. See counter-cut.md."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'finite-threshold'))
from ramp_constants import interval as iv, power, I, SCALE, ceil_div, require

P = I(iv("9.410891279546").lo, iv("9.410891279548").hi)
EPS = Q(1, 10**12)
AXES = tuple(range(5))
TANGENTS = AXES[1:]
ENDPOINTS = tuple(map(Q, ('0','.05','.126496','.20','.317488','.53',
                          '.796854','.899201','.94','1')))


def bounds(x,y):
    return I(iv(x).lo,iv(y).hi)


def lower_positive(x):
    return I(max(0,x.lo),x.hi)


def midpoint(a,b):
    return (a+b)/2


@lru_cache(maxsize=None)
def px(x):
    if x == 0:
        return iv(0)
    if x < Q(1, 500):
        return bounds(0,px(Q(1,500)))
    return power(iv(x),P)


@lru_cache(maxsize=200000)
def nth_root(lo,hi):
    if hi == 0:
        return iv(0)
    if lo <= 0:
        return bounds(0,power(I(hi,hi),1/P))
    return power(I(lo,hi),1/P)


def norm(values):
    if not values:
        return iv(0)
    if len(values)==1:
        return iv(values[0])
    s=sum((px(t) for t in values),iv(0))
    return nth_root(s.lo,s.hi)


@lru_cache(maxsize=120000)
def box_mean(fixed,variables,steps):
    """Interval mean of norm on a <=2-dimensional box using convex quadrature."""
    if not variables:
        return norm(fixed)
    partitions=[]
    for a,b in variables:
        n=max(1,ceil_div((b-a).numerator*steps,(b-a).denominator))
        partitions.append([a+(b-a)*j/n for j in range(n+1)])
    count=1
    for part in partitions:
        count*=len(part)-1
    lo=0
    for cell in product(*(range(len(t)-1) for t in partitions)):
        center=tuple(midpoint(t[j],t[j+1]) for t,j in zip(partitions,cell))
        lo+=norm(fixed+center).lo
    hi=0
    for cell in product(*(range(len(t)) for t in partitions)):
        point=tuple(t[j] for t,j in zip(partitions,cell))
        multiplicity=2**sum(0<j<len(t)-1 for t,j in zip(partitions,cell))
        hi+=multiplicity*norm(fixed+point).hi
    return I(lo//count,ceil_div(hi,count*2**len(variables)))


class Model:
    """Rows and positive perturbations before exact balancing."""
    def __init__(self,c0,c1,c2,c3,c4,jump,ret,steps):
        self.steps=steps
        self.calibrating=True
        self.rows=[
            {0:Q(c0),1:Q(1)},
            {1:Q(c1),2:Q(1)},
            {2:Q(c2),3:Q(1),4:Q(jump)},
            {3:Q(c3),4:Q(1)},
            {4:Q(c4),1:Q(ret),0:Q(1)},
        ]
        self.rows=[{i:x for i,x in row.items() if x} for row in self.rows]
        self.f=[self.mean(i,{i:1})+bounds(0,5*EPS) for i in AXES]
        self.q={}
        for i in AXES:
            for j in AXES:
                if i==j: continue
                if j not in self.rows[i]:
                    value=bounds(0,EPS)
                else:
                    value=lower_positive(self.mean(i,{i:1,j:1})+bounds(0,5*EPS)-self.f[i])
                self.q[i,j]=value
        self.calibrating=False
        self.scale=balance(self.q)
        self.selfprice={i:r.get(i,Q(0)) for i,r in enumerate(self.rows)}
        self.total=sum((self.scale[i]*(self.f[i]-self.selfprice[i]) for i in TANGENTS),iv(0))
        self.rates={(i,j):self.scale[i]*q for (i,j),q in self.q.items()}
        self.levels={}

    def mean(self,i,frozen):
        fixed=[]
        variables=[]
        for j,t in self.rows[i].items():
            x=frozen.get(j,(0,1))
            if isinstance(x,tuple):
                a,b=x
                variables.append((t*a,t*b))
            elif x:
                fixed.append(t*x)
        require(len(variables)<=2,"rows must have at most two nonself inputs")
        return box_mean(tuple(sorted(fixed)),tuple(sorted(variables)),self.steps*(3 if self.calibrating else 1))

    def terminal(self,i,fixed):
        k=tuple(sorted((j,fixed[j]) for j in self.rows[i]))
        if (i,k) not in self.levels:
            self.levels[i,k]=self.scale[i]*lower_positive(self.mean(i,fixed)+bounds(0,5*EPS)-self.selfprice[i]*fixed[i])
        return self.levels[i,k]

    def derivative(self,seg):
        if seg not in self.levels:
            a,b=seg
            w=self.mean(0,{0:1,1:seg})
            m=self.mean(0,{0:1,1:a})
            n=self.mean(0,{0:1,1:b})
            base=2*w-(b*n-a*m)/(b-a)
            require(self.rows[0][0]>=1,"bounded derivative error")
            self.levels[seg]=self.scale[0]*(base-bounds(0,5*EPS)-self.f[0])
        return self.levels[seg]


def balance(q):
    """Eliminate positive off-diagonals without subtracting near equals."""
    rates=q.copy()
    back=[]
    nodes=[1,0,2,3,4]
    while len(nodes)>1:
        k=nodes.pop()
        out=sum((rates[k,j] for j in nodes),iv(0))
        coeff={i:rates[i,k]/out for i in nodes}
        back.append((k,coeff))
        for i in nodes:
            for j in nodes:
                if i!=j:
                    rates[i,j]+=coeff[i]*rates[k,j]
    factors={1:1/sum((q[1,j] for j in AXES if j!=1),iv(0))}
    for k,coeff in reversed(back):
        factors[k]=sum((factors[i]*a for i,a in coeff.items()),iv(0))
    return factors

def graph(model,grid):
    cells=tuple(zip(grid,grid[1:]))
    lengths=[b-a for a,b in cells]
    count=len(cells)
    jumps=[count**(3-j) for j in range(4)]
    demands=[]
    edges=[]
    anchor=0
    biggest=Q(0)
    for node,index in enumerate(product(range(count),repeat=4)):
        volume=Q(1)
        for j in index:
            volume*=lengths[j]
        if volume>biggest:
            biggest=volume
            anchor=node
        fixed={0:1,**dict(zip(TANGENTS,[cells[j] for j in index]))}
        demand=volume*(model.total-model.derivative(fixed[1]))
        for i,j,step in zip(TANGENTS,index,jumps):
            fixed[i]=grid[j+1]
            cost=model.terminal(i,fixed)*(volume/lengths[j])
            fixed[i]=cells[j]
            if j+1==count:
                demand-=cost
            else:
                extra=2*grid[j+1]*model.scale[i]*model.selfprice[i]*(volume/lengths[j])
                edges.append((node,node+step,cost.lo,cost.hi,cost.lo+extra.lo,cost.hi+extra.hi))
        demands.append(demand)
    require(sum(a.lo for a in demands)<=0<=sum(a.hi for a in demands),"net demand")
    return demands,edges,anchor


def cut(demand,edges,discount=Q(0)):
    """Return unmet demand and source side of an exact minimum cut."""
    n=len(demand)
    links=[[] for _ in range(n+2)]
    caps=[]
    targets=[]
    source=n
    sink=n+1
    def arc(a,b,ab,ba):
        links[a].append(len(caps))
        links[b].append(len(caps)+1)
        caps.extend((ab,ba))
        targets.extend((b,a))
    require(sum(demand)==0,"demand conservation")
    required=0
    for i,d in enumerate(demand):
        if d>0:
            arc(source,i,d,0)
            required+=d
        elif d<0:
            arc(i,sink,-d,0)
    mul=discount.denominator-discount.numerator
    for i,j,lo,_,backward,_ in edges:
        cap=lo*mul//discount.denominator
        require(cap>=0,"negative capacity")
        arc(i,j,cap,backward*mul//discount.denominator)
    initial=caps.copy()
    def augment(i,mass):
        if i==sink:
            return mass
        while ptr[i]<len(links[i]):
            e=links[i][ptr[i]]
            j=targets[e]
            if caps[e]>0 and dist[j]==dist[i]+1:
                sent=augment(j,min(mass,caps[e]))
                if sent:
                    caps[e]-=sent
                    caps[e^1]+=sent
                    return sent
            ptr[i]+=1
        return 0
    while required:
        dist=[-1]*(n+2)
        dist[source]=0
        queue=deque([source])
        while queue:
            i=queue.popleft()
            for e in links[i]:
                j=targets[e]
                if caps[e]>0 and dist[j]<0:
                    dist[j]=dist[i]+1
                    queue.append(j)
        if dist[sink]<0:
            return required,{j for j in range(n) if dist[j]>=0}
        ptr=[0]*(n+2)
        while required:
            sent=augment(source,required)
            if not sent:
                break
            required-=sent
    # Verify the exhibited integral circulation rather than trusting the search.
    net=[0]*n
    for e in range(0,len(targets),2):
        flow=initial[e]-caps[e]
        require(flow==caps[e+1]-initial[e+1] and -initial[e+1]<=flow<=initial[e],
                "capacity violation")
        a,b=targets[e+1],targets[e]
        if a<n and b<n:
            net[a]+=flow
            net[b]-=flow
    require(net==demand,"incorrect divergence")
    return 0,set()


def test(model,grid,discount=Q(0)):
    values,edges,anchor=graph(model,grid)
    answers=[]
    for side in (1,-1):
        demand=[a.hi if side>0 else a.lo for a in values]
        demand[anchor]-=sum(demand)
        gap,subset=cut(demand,edges,discount)
        if gap:
            upper=sum((hi if i in subset else rev) for i,j,_,hi,_,rev in edges if (i in subset)!=(j in subset))-sum(
                values[i].lo for i in subset)
            answers.append((gap,len(subset),upper))
        else:
            answers.append((0,0,0))
    return answers


def info(model):
    q=model.rates
    score={}
    for perm in permutations(TANGENTS):
        a,b,c,d=perm
        score[perm]=q[d,a]-q[a,c]-q[a,d]-q[b,d]-q[0,b]-q[0,c]-q[0,d]
    lo=score[TANGENTS].lo
    hi=max(a.hi for a in score.values())
    jump=q[2,4]
    require(lo>0 and lo>8*q[2,0].hi,"nontrivial compulsory ring")
    require(jump.lo>q[2,0].hi and jump.lo*400>q[2,3].hi,"jump not covered")
    return jump.lo*1000//hi,ceil_div(jump.hi*1000,lo)


CASES=(
    ('.45','.55','1.4'),
    ('.25','.55','1.4'),
    ('.45','.8','3.2'),
    ('.65','1','2.2'),
    ('.45','1.5','3.2'),
    ('.1','1.8','3.2'),
    ('.6','2.5','4.5'),
    ('.6','2.5','3.2'),
    ('.6','2.5','3.1'),
)


def verify(refine):
    global P
    steps=20*2**refine
    require((len(ENDPOINTS)-1)**4==6561,"grid")
    for c,j,r in CASES:
        model=Model('1.1','1.25',c,'.01','.05',j,r,steps)
        lo,hi=info(model)
        results=test(model,ENDPOINTS,Q(1,10000))
        require(all(a==0 for a,_,_ in results),(c,j,r,results))
        print(c,j,r,"1000*J/U in",lo,hi,"both flows saturated",flush=True)

    # Separate positive control: switch the exponent and invalidate every table of norms.
    P=iv(10)
    px.cache_clear()
    nth_root.cache_clear()
    box_mean.cache_clear()
    model=Model("2","0","0","0","0","0","0",100)
    grid=tuple(ENDPOINTS[j] for j in (0,2,4,6,7,9))
    results=test(model,grid)
    require(all(a>0 and n==6 and b*1000000 < -680*SCALE for a,n,b in results),
            ("positive control",results))
    print("PASS: certified finite cuts. Positive control p=10, six cells, D < -0.000680.")


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--refine",type=int,choices=(0,1,2),default=0)
    verify(opts.parse_args().refine)
