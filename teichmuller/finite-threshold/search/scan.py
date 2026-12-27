from coupled import *
def seeds(P):
    x,y,z=P.edges
    # Randomized nested sections, cut-outs, unions/intersections of 2-4 boxes
    q=np.array([.08251166652928973,.15043,.54812])
    while True:
        mode=rng.integers(0,6)
        if mode==0:
            rates=np.exp(rng.uniform(-.8,.8,3))*q
            t,l,h=rates
            dev=rng.uniform(.1,2)
            m=(x>1-t*(1+dev*(y-l/2)/l))&(y<l*(1+dev*(z-h/2)/h))&(z<h*(1+dev*(x-1+t/2)/t))
        elif mode==1:
            m=sample(P).astype(bool)
            for j in range(1+rng.integers(3)):
                lo=rng.uniform(0,1,3)
                hi=lo+rng.uniform(0,1,3)*(1-lo)
                m|=np.all((P.edges>=lo[:,None])&(P.edges<=hi[:,None]),axis=0)
        elif mode==2:
            V=rng.uniform(0,.9,3)
            m=(x>V[0])|(y>V[1])
            m&=z<V[2]
        elif mode==3:
            ds=rng.uniform(.2,1,3)
            dm=rng.uniform(0,1,5)
            m=(x**dm[0]+dm[2]*y**dm[1]>1)&(z<ds[2])
        elif mode==4:
            m=np.ones_like(x,dtype=bool)
            for j in range(1+rng.integers(5)):
                lo=rng.uniform(0,1,3)
                m&=~np.all((P.edges- lo[:,None])*rng.choice([1.,-1.],3)[:,None]>0,axis=0)
        else:
            t,l,h=q*np.exp(rng.uniform(-.5,.5,3))
            m=(x>=1-t)&(y<l)&(z<h)
            lo=np.array([1-t,0,0])+np.array([t,l,h])*rng.uniform(0,1,3)
            mm=np.all((P.edges-lo[:,None])*rng.choice([1.,-1.],3)[:,None]>0,axis=0)
            m&=~mm
        if 2<m.sum()<len(x)-1:yield m.astype(float)
def explore(P,rounds):
    start=time.perf_counter()
    init=monitor(P)
    candidate=init.copy()
    seen={}
    best=1000.
    masks=seeds(P)
    counts=[0]*6
    weights=(P.R[:,1:]>0).sum(axis=1)
    best_mixed=100.
    valid=[]
    for j in range(4):
        valid.append(np.flatnonzero(np.all(P.Q[j,:,1:j+1]<1e-30,axis=1)&((P.R[:,0]<=1.1)|(j==0))))
    sample_curve=sample(P)
    for it in range(rounds):
        mode=it%5
        if mode==0:
            r=np.array([rng.choice(x) for x in valid]);r[0]=rng.choice(np.where(P.R[:,0]>=.5)[0])
            loss,mask=P.cut(r)
            counts[0]+=1
            if loss < -1e-7:
                print('FOUND1',it,loss,r,P.R[r])
            if mask.sum()==0 or mask.sum()==len(mask):
                continue
        elif mode==1:
            # Start with a random coupled perturbation of one active row.
            r=init.copy()
            for j in rng.choice(4,rng.integers(1,4),replace=False):
                r[j]=rng.choice(valid[j])
            bias=rng.uniform(0,2)*(sample_curve-.5)
            loss,mask=P.cut(r,bias)
            counts[1]+=1
        else:
            mask=next(masks)
        for step in range(4):
            costs=P.measure(mask)
            if costs is None:break
            costs[1:,P.R[:,0]>2]=1e6
            for j in range(1,4):
                allow=np.zeros(P.N,bool);allow[valid[j]]=True
                costs[j,~allow]=1e7
            price,r=P.policy(costs,init)
            if price < best: best=price
            if np.max(weights[r])>1: best_mixed=min(best_mixed,price)
            if price< -1e-5:
                print('FOUND2',it,price,r,P.R[r]); np.save('negative.npy',mask);return
            key=tuple(r)
            new=key not in seen
            if new:
                counts[2]+=1
                if np.any(weights[r]>1):counts[3]+=1
                val,opt=P.cut(r)
                if val< -1e-7:
                    print('FOUND3',it,val,r,P.R[r]); np.save('negative.npy',opt);return
            seen[key]=min(price,seen.get(key,100))
            if it%3==0:
                bias=10**rng.uniform(-5,-.2)*(mask-.5)
            else:
                masses=P.W*mask
                mu=mass_pct=masses.sum()
                bias=(rng.uniform(.05,2)+price)*(mask-max(.2,mu))
            val,newmask=P.cut(r,bias)
            counts[4]+=1
            if np.array_equal(newmask,mask):break
            counts[5]+=1
            mask=newmask
        if it % 1000==999:print('running',it+1,counts,best,best_mixed,round(time.perf_counter()-start,2),flush=True)
    print('done',rounds,counts,'best',best,'mixed',best_mixed,'elapsed',time.perf_counter()-start)
    print('best mixing cases')
    for k,v in sorted(((k,v) for k,v in seen.items() if np.any(weights[list(k)]>1)),key=lambda x:x[1])[:5]:
        print(k,v,P.R[list(k)])
if __name__=='__main__':
    P=Problem(float(sys.argv[1]),grid_default(),5)
    explore(P,int(sys.argv[2]))
