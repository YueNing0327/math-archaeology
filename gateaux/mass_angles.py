"""Worst-mass eight-site test for W; lengths scaled by 1000."""
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from weighted_angles import S,lower,read,require,scalar_kernel,secants,coordinates,angular
from eight_sites_rank_nine import triple,inverse,spec,short,gmax as p_residual
from refined_spectra import GOALS as FINE
from verify_dense_windows import GOALS
from inradius import SPECTRA,rank

# Min (strict), max (inclusive), F8, F7, R.
BINS=[(96,100,3167,851,2071),(100,104,2731,746,1775),(104,110,2460,585,1592),
      (110,114,2152,524,1385),(114,116,2018,524,1296),
      (116,118,1896,497,1215),(118,120,1784,497,1140),
      (120,122,1704,451,1072),(122,124,1588,451,1011),
      (124,125,1545,441,980),(125,126,1533,441,954),(126,128,1464,431,929)]
require(S==10**8)



def tighten():
    # Re-evaluate the three rank-eight windows used by the final multiplier.
    cells=[[[0,24],[51,128]],[[0,2],[18,128]],[[0,110],[126,128]]]
    rows=read('rank_nine_windows')[3:]
    for row,spans in zip(rows,cells,strict=True):
        require(row['slices']==spans and row['count']==8)
        x=row['nodes']
        V=spec.axis_vectors(row['axes'],[[spec.sample(i,j) for j in x] for i in x])
        t,u=row['t'],row['u']
        require(spec.dot(t,t)<=spec.U**2 and spec.dot(u,u)<=spec.U**2 and u[0]==0)
        z=sum(spec.cube_root((a+b)**2*c*spec.F**3//(spec.U**2*spec.P))
              for a,b,c in zip(t,u,row['w'],strict=True))
        row['h']=isqrt(z**3//(spec.F*1527**2))
        require(z**3>=spec.F*(1527*row['h'])**2)
        for l,r in sorted(spans,key=lambda q:q[0]-q[1]):
            if r-l>=12:spec.uniform(dict(row,interval=[l,r]),V)
            else:short(row,V,l,r)
        print('Tightened F8',spans,'>= 1527')


def spectral_data():
    rows=read('dense_windows')
    edge=96
    for d,end,f,g,r in BINS:
        require(d==edge and d<end)
        edge=end
        require(any(a>=end and b>=1000*g for a,b,c in SPECTRA))
        if end in GOALS:
            require(FINE.get(end,GOALS[end])>=f)
            windows={(row['interval'][0],rank(row)[1]) for row in rows
                     if row['count']==8 and row['interval'][1]-row['interval'][0]==end+1}
            require({u for u,v in windows if v>=r*1000}==set(range(128-end)))
        else:
            require((end,f) in ((100,3167),(104,2731),(126,FINE[126]),(128,1464)))
            require(any(a>=end and c>=1000*r for a,b,c in SPECTRA))
    require(edge==128)
    for row,(gap,extra) in zip(read('sleeve_windows')[1:3],[(605,466),(694,546)],strict=True):
        require(row['slices']==([[0,42],[86,128]] if gap==605 else [[0,39],[89,128]]))
        require(extra*row['h']<=10**12)
    print('Spectral interface:',len(BINS),'bins; sleeve heights verified.')


def proposal():
    rows=read('angle_operators')
    rows.append([read('anchor_operators')['cases'][0]['y']])
    specs=[(550,980,114305,0,0),(650,1090,87691,0,0),
           (750,1220,63872,0,0),(920,1475,20040,0,0),
           (1000,1455,28594,694,1389),(1000,1364,44592,605,1054),
           (1000,1407,36802,605,1230)]
    maps=[(w,n,ep,row[0],gap,face) for (w,n,ep,gap,face),row in zip(specs,rows,strict=True)]
    for (n,gap,face),(y,H) in zip([(1282,-1640,1130),(1245,-1527,0)],read("rank_nine_operators")):
        maps.append((1000,n,91600,y,gap,face))

    y,H=read("rank_nine_operators")[0]
    points=coordinates(read("anchor_operators")["axes"])
    require(angular(y,H,points,1320)[0]<=91600)
    Z=scalar_kernel(inverse(1320,H),points)
    triple(Z,secants(Z),31,35,71,32)
    maps.append((1000,1320,91600,y,-1813,1130))
    return maps


def gmax(end,r):
    a=617*S//1000
    if end<=100:a=min(a,310*S//1000+2*r)
    if r<=2*S:
        a=min(a,isqrt((609*S//1000)**2+120*r*r//10**6)+1)
        if end<=110:
            a=min(a,isqrt((576*S//1000)**2+180000*r*r//10**6)+1)
    return a


def scalar(maps,tau,nine=False):
    T=tau*S//1000
    if nine:
        # Use the eight-site squared increment from the older F7 >=431.
        require((617*S//1000)**2+(1000*S//431+1)**2<T*T+8*S*T)
    else:
        require(1004*(T+4*S-isqrt((4*S)**2+(617*S//1000)**2)-1)>1000*S)
    total=0
    for d,end,F8,F7,R in BINS:
        if nine and d==96:d=95
        ops=[(w,n,ep,lower(y,d),gap,face) for w,n,ep,y,gap,face in maps]
        todo=[(0,4*S,0,S,0)]
        depth=count=0
        while todo:
            l,r,x,y,h=todo.pop()
            count+=1
            depth=max(depth,h)
            g=p_residual(r) if nine else gmax(end,r)
            require(T+l>isqrt(l*l+g*g)+1)
            K=S*S//(T+l-isqrt(l*l+g*g)-1)+1
            if K*1000<1004*S:continue
            q=isqrt(S*S-x*x)+1
            b=0
            done=False
            for _ in range(12):
                root=isqrt(S*S+b*b)
                f=1000*K-F7*b
                # f/S is an upper bound on b_true L.
                a=b*(root+1)*g*q
                if b>0 and a<=b*b*T*S:
                    require(r>0)
                    f=min(f,1000*(r*S**3+a-b*b*T*S)//(T*S*r)+1)
                if f<b*R:
                    done=True
                    break
                z=0

                for w,n,ep,c,gap,face in ops:
                    if gap<0:
                        if -gap*b<1000*K or (face and 2*f*S>face*(S*S+b*b)) or (not face and d<126):
                            continue
                    elif gap:
                        low=isqrt((gap*S)**2+({694:546,605:466}[gap]*b)**2)
                        if b*gap+root*low//S<1000*K or 2*f*S>face*(S*S+b*b):
                            continue
                    cap=ep*f*S//(10**9*root)+1
                    high=isqrt((w*S)**2+(1000000-w*w)*y*y)+1
                    z=max(z,(c-cap)*S*1000*w//(n*high))
                z=min(z,S)
                if z<=b:break
                b=z

            if done or max(b*F8,(b+isqrt(S*S+b*b))*F7)>=1000*K:continue
            if b>0 and all((S*S+b*b)*(u*y+g*q)**2<=b*b*(u+T)**2*S*S for u in (l,r)):continue
            if h>=40:
                print('Unresolved',d,l,r,x,y,b,K,flush=True)
                raise ArithmeticError('unresolved scalar box')
            if h%2==0:
                a=(l+r)//2
                todo.extend(((l,a,x,y,h+1),(a,r,x,y,h+1)))
            else:
                a=(x+y)//2
                todo.extend(((l,r,x,a,h+1),(l,r,a,y,h+1)))
        print('Span',d,'to',end,'boxes',count,'depth',depth,flush=True)
        total+=count
    print('Total',total,'boxes. Eight-point',('P' if nine else 'W'),'difference <=',tau,'x 1e-6')


if __name__=='__main__':
    spectral_data()
    tighten()
    maps=proposal()
    scalar(maps,1050)
    scalar(maps,984,nine=True)
