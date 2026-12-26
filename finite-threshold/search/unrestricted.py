from coupled import *
def vary(P,rounds,bar=False):
    start=time.perf_counter()
    init=monitor(P)
    seen={}
    weights=(P.R[:,1:]>0).sum(axis=1)
    arg=np.arange(4)
    valid=np.flatnonzero(P.R[:,0]<=1.0)
    bestP=[]
    inactive=0; mixed=0; cuts=0
    for it in range(rounds):
        if it % 3==0:
            r=rng.choice(valid,4)
            r[0]=rng.choice(np.where(P.R[:,0]>=.5)[0])
        else:
            r=init.copy()
            for j in rng.choice(4,1+(it%3),replace=False):
                if j==0: r[j]=rng.choice(np.where(P.R[:,0]>=.6)[0])
                else: r[j]=rng.choice(valid)
        mix=invariant(P.flow[arg,r])
        if mix[0]<.02:
            inactive+=1;continue
        if np.max(weights[r])>1:mixed+=1
        if tuple(r) in seen:continue
        seen[tuple(r)]=True
        cuts+=1
        cost,mask=P.cut(r)
        if cost< -1e-9:
            bestP.append((cost,it,r,mix,mask))
            if len(bestP)>20:bestP=sorted(bestP,key=lambda s:s[0])[:20]
            if cost< -1.e-5:
                print('POSSIBLE',cost,it,r,mix,P.R[r],flush=True)
                break
        if it%5000==4999:print(it, inactive, mixed,cuts,time.perf_counter()-start,flush=True)
    print('Tested',rounds,'effective',cuts, 'dropped',inactive,'mixed overall',mixed,time.perf_counter()-start)
    if bestP:
        bestP.sort(key=lambda z:z[0])
        np.save('flagged.npy',np.array([v[4] for v in bestP]))
        for cost,it,r,mix,mask in bestP[:4]:
            print(cost,it,r.tolist(),mix,mask.sum(),P.R[r])
    else:print('No violation.')
if __name__=='__main__':
    P=Problem(float(sys.argv[1]),grid_default(),5)
    vary(P,int(sys.argv[2]))
