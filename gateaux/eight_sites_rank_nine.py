"""Eight-point P certificate following weighted_angles and projection_regression.
Run the cited older certificates separately. No floating-point tests.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from weighted_angles import (read, lower, SPANS, S, angular, coordinates, require,
                    scalar_kernel, secants, product, isqrt, Q)
from verify_anchors import inverse
import spectral as spec

def short(g,V,l,r):
    # Only the first or last two cells, using the nearest twelve nodes.
    require((l,r) in ((0,2),(126,128)))
    start=0 if l==0 else 117
    grid=range(start,start+12)
    beta=[spec.P-u-7 for u in g['w'][1:]]
    b={}
    for i in grid:
        row=[spec.sample(i*spec.K,j) for j in g['nodes']]
        b[i]=[spec.dot(row,z)//spec.Z for z in V]
        require(max(map(abs,b[i]))<2*spec.D)
    inner=[]
    for i in grid:
        inner.append([spec.sample(i*spec.K,j*spec.K)-
            sum(k*x*y for k,x,y in zip(beta,b[i],b[j]))//(spec.P*spec.D)
            for j in grid])
    limit=(Q(g['h'],spec.F)-spec.REST)**2*spec.D*spec.SCALE**2
    for cell in range(l,r):
        for row in spec.CONTROLS[cell-start]:
            hi=spec.dot(row,[spec.dot(line,row) for line in inner])+spec.U*sum(map(abs,row))**2
            require(hi<=limit)

def spectral_checks():
    cases=[(7,[[31,128]],1130),(7,[[0,96]],1130),
           (8,[[0,35],[66,128]],1640),(8,[[0,24],[51,128]],1515),
           (8,[[0,2],[18,128]],1515),(8,[[0,110],[126,128]],1515)]
    for g,(n,spans,target) in zip(read("rank_nine_windows"),cases,strict=True):
        require(g['count']==n and g['slices']==spans)
        x=g['nodes']
        require(all(type(i)==int and 0<=i<=128*spec.K for i in x))
        require(all(len(a)==len(x) and all(type(i)==int for i in a) for a in g['axes']))
        require(type(g['h'])==int and all(type(i)==int for i in g['w']))
        V=spec.axis_vectors(g['axes'],[[spec.sample(i,j) for i in x] for j in x])
        for l,r in sorted(spans,key=lambda q:q[0]-q[1]):
            if r-l>=12:
                spec.uniform(dict(g,interval=[l,r]),V)
            else:
                short(g,V,l,r)
        t,u=g['t'],g['u']
        require(len(t)==len(u)==n and min(t+u)>=0 and all(type(v)==int for v in t+u))
        require(spec.dot(t,t)<=spec.U**2 and spec.dot(u,u)<=spec.U**2 and u[0]==0)
        require(n==8 or sum(u)==0)
        z=sum(spec.cube_root((a+b)**2*c*spec.F**3//(spec.U**2*spec.P)) for a,b,c in zip(t,u,g['w']))
        bound=isqrt(z**3//(spec.F*g['h']**2))
        print("Trace",n,spans,">=",bound,flush=True)
        require(bound>=target)


def triple(W,R,lo,mid,end,right):
    failed=[]
    for a,b,c in product(range(lo),range(mid,end),range(128-right,128)):
        X=R[a][a]+R[a][b]+R[a][c]
        Y=R[b][b]+R[b][a]+R[b][c]
        Z1=R[c][c]+R[c][a]+R[c][b]
        tests=[]
        for i,j,k in product((a,a+1),(b,b+1),(c,c+1)):
            y=-W[j][j]-Y
            require(y>0)
            tests.append(((W[i][i]+X)*y+W[i][j]**2,
                          W[i][k]*y+W[i][j]*W[j][k],
                          (W[k][k]+Z1)*y+W[k][j]**2))
        if all(x<0 for x,_,_ in tests) or all(z<0 for _,_,z in tests):continue
        h,u,v=map(sum,zip(*tests))
        if all(x*v*v-2*t*u*v+z*u*u<0 for x,t,z in tests):continue
        if all(z*h*h-2*t*u*h+x*u*u<0 for x,t,z in tests):continue
        failed.append((a,b,c))
    print('Triple boxes',lo*right*(end-mid),'failed',len(failed))
    require(not failed)


def covers(vertices,u,v,w):
    # basis columns (v,-u,0),(0,-w,v) of a plane orthogonal to (u,v,w)
    if v==0:return False
    for x,y,z,t,s,r in vertices:
        A=x*v*v-2*t*u*v+y*u*u
        C=z*v*v-2*r*w*v+y*w*w
        B=s*v*v-r*u*v-t*v*w+y*u*w
        if A>=0 or A*C<=B*B:return False
    return True

def alternate(W,R,lo,mid,end,right):
    failed=[]
    for a,b,c in product(range(lo),range(mid,end),range(128-right,128)):
        X=R[a][a]+R[a][b]+R[a][c]
        Y=R[b][b]+R[b][a]+R[b][c]
        Z=R[c][c]+R[c][a]+R[c][b]
        test=[(W[i][i]+X,W[j][j]+Y,W[k][k]+Z,W[i][j],W[i][k],W[j][k])
              for i,j,k in product((a,a+1),(b,b+1),(c,c+1))]
        x,y,z,t,s,r=map(sum,zip(*test))
        u,v,w=1,1,1
        for _ in range(8):
            u,v,w=x*u+t*v+s*w,t*u+y*v+r*w,s*u+r*v+z*w
            if covers(test,u,v,w):break
        else:failed.append((a,b,c))
    print('Triple boxes',lo*right*(end-mid),'failed',len(failed))
    require(not failed)


def proposals():
    # Seven archived inequalities; W is contained in P.
    rows=read('angle_operators')
    rows.append([read('anchor_operators')['cases'][0]['y']])
    specs=[(550,980,114305,0,0),(650,1090,87691,0,0),
           (750,1220,63872,0,0),(920,1475,20040,0,0),
           (1000,1455,28594,694,1389),(1000,1364,44592,605,1054),
           (1000,1407,36802,605,1230)]
    maps=[(w,n,ep,row[0],gap,face) for (w,n,ep,gap,face),row in zip(specs,rows,strict=True)]
    # New cases: negative gap marks an F8 (not F7) exclusion test.
    points=coordinates(read("anchor_operators")["axes"])
    cases=[(1282,-1640,1130,triple,(31,35,66,32)),
           (1245,-1515,0,alternate,(18,24,51,18))]
    for (n,gap,face,check,boxes),(y,H) in zip(cases,read("rank_nine_operators"),strict=True):
        require(angular(y,H,points,n)[0]<=91600)
        E=inverse(n,H)
        Z=scalar_kernel(E,points)
        check(Z,secants(Z),*boxes)
        maps.append((1000,n,91600,y,gap,face))
    return maps

def gmax(r):
    # In units of 1e-3 times S. Direct projection bound relaxed to 0.617.
    lines=[(252418,224),(256985,215),(280285,174),(348108,89),
           (397652,45),(465883,12),(536894,1)]
    return min(617*S//1000,*((a*S+1000*b*r)//10**6+1 for a,b in lines))

def scalar(maps,tau):
    # All lengths in 1e-3 units. T,r,w,b,K,g,c,F7,F8 are stored times S.
    T=tau*S//1000
    require(1004*(T+50*S-isqrt((50*S)**2+(617*S//1000)**2)-1)>1000*S)
    for d,F8,F7 in SPANS:
        ops=[(w,n,ep,lower(y,d),gap,face) for w,n,ep,y,gap,face in maps]
        todo=[(0,50*S,0,S,0)]
        depth=total=0
        while todo:
            l,r,x,y,h=todo.pop()
            total+=1;depth=max(depth,h)
            # K < 1/(T+l-sqrt(l^2+E^2))
            K=S*S//(T+l-isqrt(l*l+gmax(r)**2)-1)+1
            if K*1000<1004*S:continue
            b=0
            for _ in range(9):
                # b*L/1000 <= K - F7*b/1000; hence a cap on bL/(1000 sqrt(1+b^2))
                root=isqrt(S*S+b*b)
                f=1000*K-F7*b
                if f<=0:break
                z=0
                for w,n,ep,c,gap,face in ops:
                    if gap<0:
                        if -gap*b<1000*K or (face and 2*f*S>face*(S*S+b*b)) or (not face and d<126):continue
                    elif gap and ((b+root)*gap<1000*K or
                                2*f*S>face*(S*S+b*b)):continue
                    # c <= b*n/1000 * sqrt(1+(1000^2/w^2-1)*y^2) + ep/1e9 * cap
                    cap=ep*f*S//(10**9*root)+1
                    high=isqrt((w*S)**2+(1000000-w*w)*y*y)+1
                    z=max(z,(c-cap)*S*1000*w//(n*high))
                z=min(z,S)
                if z<=b:break
                b=z

            if b*F8>=1000*K:continue
            # w = ||Pe|| is in [x,y].
            g=gmax(r)
            q=isqrt(S*S-x*x)+1
            # convex dependence on norm r for a fixed angular box
            if b>0 and all((S*S+b*b)*(u*y+g*q)**2<=b*b*(u+T)**2*S*S for u in (l,r)):continue
            if h>=37:
                print('FAIL',d,l/S,r/S,x/S,y/S,b/S,K/S,flush=True)
                raise ArithmeticError('unresolved scalar box')
            if h%2==0:
                a=(l+r)//2
                todo.extend(((l,a,x,y,h+1),(a,r,x,y,h+1)))
            else:
                a=(x+y)//2
                todo.extend(((l,r,x,a,h+1),(l,r,a,y,h+1)))
        print('Span >',d,'boxes',total,'max depth',depth,flush=True)
    print('Long eight-point P inequality <=',tau,'x 1e-6')


if __name__=='__main__':
    spectral_checks()
    scalar(proposals(),1000)
