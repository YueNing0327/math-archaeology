"""Emit dyadic cuboids for the two endpoint geometric prices.
Only Lean's binary checks and the closed-box interpolation theorem are used.
"""
from make_cells import q, I, S, one, HERE, head, count, zlit
from HexReserveCells import mx, zero, two, join, C, splice, slope, K, cost
from itertools import product
from functools import lru_cache
import argparse

# slope in 10^-4 (-1 denotes the negative tag), band, R, caps in 10^-3
ROWS = [(-10000, 0, 0, 1494, 3770),
        (-10000, 1, 0, 1883, 5434),
        (-10000, 1, 1, 3494, 6777),
        (-10000, 1, 2, 7040, 8643),
        (-10000, 2, 0, 2667, 9021),
        (-10000, 2, 1, 2744, 9358),
        (-10000, 2, 2, 5150, 9803),
        (0, 0, 0, 1368, 2875),
        (0, 1, 0, 1567, 4043),
        (0, 1, 1, 3491, 5514),
        (0, 2, 0, 1968, 6457),
        (0, 2, 1, 2741, 7115),
        (5000, 0, 0, 1200, 1618),
        (5000, 1, 0, 1304, 2380),
        (5000, 1, 1, 3323, 3898),
        (5000, 2, 0, 1513, 4293),
        (5000, 2, 1, 2478, 4937),
        (10472, 0, 0, 823, 823),
        (10472, 1, 0, 823, 940),
        (10472, 1, 1, 2943, 2945),
        (10472, 2, 0, 823, 1933),
        (10472, 2, 1, 1994, 2499)]
F=q(20472)/q(10000)
M=F-one
L=I(71647300586340*10**28,71647300586349*10**28)
blank=(0,0)
def price(t,h):
    x, y, z = one.cap(t), mx(zero, splice.cap(t)-one), mx(zero,t-splice)
    b0 = q(350)*(x*x*x)/q(3000)-q(60)*(x*x*x*x)/q(4000)
    gap = zero
    if t.hi > join.lo:
        r = mx(join,t)
        m = slope(r)
        g = (one+m).log(h)
        dual = (one+m)*mx(zero,g-C)-mx(zero,m-one)
        line = m*r-q(4000)*((one+m)*g-m)-dual
        gap = line-(q(535)*r-cost)
    else: h.append(blank)
    return b0+q(290)*y+K*y*y/two+q(535)*z+gap
def plus(x):
    t=L.cap(mx(zero,x))
    return t.exp()-one-t+M*mx(zero,x-L)

@lru_cache(50000)
def points(pos,n,R,m,u,y,t):
    h=[]
    r=(-y).exp()
    A=one+q(157)+u
    V=one+r*(q(157)+u)
    T=y+A-V
    if R.hi==0:
        tax=zero
        h.append(blank)
    else: tax=R*(u.log(h)+u)
    if pos:
        cost=(one+m)*(one+m).log(h)-m
        h.append(blank)
        J=m*T+(one-m/M)*plus(T)
        extra=-(one-R+m)*(u+y)-cost-n*J
    else:
        B=price(t,h)
        P=plus(T-t)-price(mx(zero,-(T-t)),h)
        extra=(R-one)*t-(one+n)*B-n*P
    return [((A*M+u+n*(A*M-y-r*V*(a-k*T))-tax)+extra).hi
        for a,k in [(zero,zero),(M,q(520)),(M-q(67),q(380))]],h

def split(args,box,depth=0):
    pos,n,R,m,B=args
    c=(n*F,q(18000)*n,zero if pos else (one+n)*q(520)+n*F)
    weights=[d*((z.high()-z.low())*(z.high()-z.low())) for d,z in zip(c,box)]
    toll=sum(weights,zero)/q(8000)
    h=[]
    score=[-100*S]*3
    for u,y,t in product(*[(a.low(),a.high()) for a in box]):
        vs,hh=points(pos,n,R,m,u,y,t)
        score=list(map(max,score,vs))
        h.extend(hh)
    if min(score)+toll.hi<=B.lo:
        while h and h[-1]==blank: h.pop()
        return [score.index(min(score)),h]
    if depth>=34: raise ValueError(args,box,score,toll)
    i=max(range(3),key=lambda j:weights[j].hi)
    return ('bis'+'UYT'[i],*(split(args,box[:i]+[x]+box[i+1:],depth+1) for x in box[i].children()))

def data():
    for j,(m,b,r,x,y) in enumerate(ROWS):
        pos=m>=0
        us=[0,1200,3100,6932]
        u=I(us[b]*10**38,us[b+1]*10**38)
        for n,B in [(0,x),(9,y)]:
            args=(pos,q(1000*n),q(1000*r),q(max(0,m))/q(10000),q(B))
            t=split(args,[u,I(0,2*S),I(0,(0 if pos else 3*S))])
            yield j,n,t

def render(t):
    if isinstance(t,list):
        i,h=t
        ts=', '.join('q 0' if a==b==0 else f'guess {zlit(a)} {zlit(b)}' for a,b in h)
        return f".tip {i} [{ts}]"
    return f".{t[0]} ({render(t[1])}) ({render(t[2])})"

def emit(where):
    code = head().replace("IntervalCover","HexGeoRows").replace("make_cells.py","make_hex_geo.py").replace(
        "namespace JointEntropy.Cert","namespace JointEntropy.Hex.Eval.Check\nopen JointEntropy.Cert")
    end = "end JointEntropy.Hex.Eval.Check\n"
    files=[]
    total=0
    main=""
    def cert(t,name,root,box,pub=True):
        decl=("theorem " if pub else "private theorem ")+name+" : "+root+" "+" ".join(box)+" :=\n"
        if count(t)<=10:
            return f"private def {name}Data : Cut :=\n  {render(t)}\n\n"+decl+f"  ⟨{name}Data, by decide +kernel⟩\n\n"
        s=""
        for d,v in zip(['left','right'],t[1:]):
            b=box.copy()
            b['UYT'.index(t[0][-1])]+='.'+d
            s+=cert(v,name+'_'+d,root,b,False)
        return s+decl+f"  Tiled.{t[0]} {name}_left {name}_right\n\n"

    def go(t,name,root,box):
        nonlocal total,main
        if count(t)<=64:
            if not files or total+count(t)>68:
                total=0
                files.append(code)
            total+=count(t)
            files[-1]+=cert(t,name,root,box)
            return
        for d,v in zip(['left','right'],t[1:]):
            b=box.copy()
            b['UYT'.index(t[0][-1])]+='.'+d
            go(v,name+'_'+d,root,b)
        main+=f"private theorem {name} : {root} {' '.join(box)} :=\n  Tiled.{t[0]} {name}_left {name}_right\n\n"
    for i,n,t in data():
        r=f"(row {i})"
        root=f"Tiled {r}.tagged (q {1000*n}) {r}.R {r}.m (q {r}."+("last)" if n else "first)")
        go(t,f"patch_{i}_{n}",root,[f"(band {r}.idx)","(bounds 0 2000)",f"(road {r}.tagged)"])
    imports=""
    for i,s in enumerate(files):
        (where/f"CellsHexGeo{i}.lean").write_text(s+end,encoding="utf8")
        imports+=f"import JointEntropy.CellsHexGeo{i}\n"
    main+="theorem safe_row (i : ℕ) : (row i).Safe := by\n"
    for i in range(len(ROWS)):
        if i+1<len(ROWS):
            main+=f"  rcases i with _|i\n  · exact ⟨patch_{i}_0,patch_{i}_9⟩\n"
        else: main+=f"  exact ⟨patch_{i}_0,patch_{i}_9⟩\n"
    (where/"CellsHexGeo.lean").write_text(imports+"\nnamespace JointEntropy.Hex.Eval.Check\nopen JointEntropy.Cert\n\n"+main+end,encoding="utf8")
    print(len(files))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--staging',action='store_true')
    args=parser.parse_args()
    emit(HERE.parent/'.build/budget/JointEntropy' if args.staging else HERE)
