"""Produce untrusted subdivision and rounding hints. Only decide +kernel certifies them."""
import math,sys
from pathlib import Path
D=10**12
noop="⟨⟨0,0⟩,⟨0,0⟩⟩"
def vec(*xs):return "⟨"+",".join(xs)+"⟩"
def Q(h,w):
    t=min(1,h); m=min(t,w); s=.5-.52*t**2+.152*t**7
    if not w:return s
    return min(s,(.5-1.041/6*w*w+.0171*w**7 if w<=1 else 1.061/(3*w)-.009/w**9)-(.342-.152*m**5)*m**3/w)
def P(h,w):
    s=1-.98*min(h,.5)
    if not w:return s
    return min(s,(1-.509*w+.0163*w**7 if w<=1 else .514/w)-.53*min(h,.65,.65*w)**2/w)
def hints(l,H,a,b,strong):
    z=Q(l,a);J=Q(l/b,1/b);v=z if H is None else H*P(l,a)/.873; X=l/.894;t=.032*a
    def good(f,j,A):
        m=math.ceil((max(f,j)+math.hypot(max(f,j),math.sqrt(2.92)*min(f,j)))*D)+15
        y=math.ceil(((D+m+1)/(2*D))**(143/128)*D)+15
        if min(f,j)<-1e-12 or m>D or y+(max(0,(A-t*j)/(2*X))+2e-12)**(143/128)*D>D-20:raise ArithmeticError
        return vec(str(m),str(y))
    def edge(f,A):return vec(good(f,0,A),good(f,min(J,A/t) if t else J,A))
    def band(d,k,L,U):
        def E(A):return edge(min(z-A/k,(v-1.001*A/k)/d),A)
        def cut(A):return E(A) if L-1e-15<=A<=U+1e-15 else noop
        return vec(E(L),E(U),cut(k*(v-d*z)/(1.001-d)),cut(t*J))
    return vec(edge(0,.85*min(z,v)),edge(0,.883*min(z,v/.79)) if strong else noop,
        band(.36,.882,0,.882*.25/.641*min(z,v/.61)),band(.118,.883,.492*min(z,v/.61),.672*min(z,v/.79)))
def tree(l,H,a,b,strong,dep=0):
    try:return (1,"(.leaf "+hints(l,H,a,b,strong)+")")
    except ArithmeticError:
        if dep>30:raise ValueError((l,H,a,b))
        if H is not None and (H-l)*(1+a)>l*(b-a):
            m=(l+H)/2; name="height";p=tree(l,m,a,b,strong,dep+1);q=tree(m,H,a,b,strong,dep+1)
        else:
            m=(a+b)/2;name="width";p=tree(l,H,a,m,strong,dep+1);q=tree(l,H,m,b,strong,dep+1)
        return (p[0]+q[0],name,p,q)
def render(t):
    if t[0]==1:return t[1]
    return "(."+t[1]+"\n"+render(t[2])+"\n"+render(t[3])+")"
def header(deps):return ["import JointEntropy.PentCredit"+n for n in deps]+["","namespace JointEntropy.PentCredit","set_option maxRecDepth 32768","set_option maxHeartbeats 8000000",""]
def emit(n,a):Path("JointEntropy/PentCredit"+n+".lean").write_text("\n".join(a+["end JointEntropy.PentCredit",""]),encoding="utf-8")
cuts=[100000000,10000000000,100000000000,530000000000,D,D]
roots=[]
for i in range(5):
    roots.append(tree(cuts[i]/D,cuts[i+1]/D if i<4 else None,0,8,i>=3))
print([t[0] for t in roots])
defs=header(["Tree"])
for i in range(5):defs.append(f"def root{i} : Box := ⟨pt {cuts[i]},pt {cuts[i+1]},pt 0,pt {8*D},{str(i>=3).lower()},{str(i==4).lower()}⟩")
emit("Roots",defs)
batch=int(sys.argv[1]);size=int(sys.argv[2]);parts=[];agg=[]
def split(t,expr):
    n="cover_"+expr.replace(".","_")
    if t[0]<=size:
        parts.append([f"private def {n}_hints : Tree :=",render(t),f"theorem {n} : Covered {expr} := ⟨{n}_hints, by decide +kernel⟩",""])
    else:
        a,b=(".low",".high") if t[1]=="height" else (".left",".right")
        p=split(t[2],expr+a);q=split(t[3],expr+b)
        comb="Covered.height rfl" if t[1]=="height" else "Covered.width"
        agg.append(f"theorem {n} : Covered {expr} := {comb} {p} {q}")
    return n
for i,t in enumerate(roots):split(t,"root"+str(i))
deps=[]
for i in range(0,len(parts),batch):
    n="Cells"+str(i//batch);deps.append(n)
    emit(n,header(["Roots"])+sum(parts[i:i+batch],[]))
    if "sample" in sys.argv:break
else:emit("Cells",header(deps)+agg)
print(len(parts),"fragments",len(deps),"modules")
