"""Propose rational cuts. Lean verifies every split and every terminal bound."""
from pathlib import Path
from math import log, sqrt, ceil, floor
S = 10**12
ROOT = Path(__file__).resolve().parent / "JointEntropy"
BANDS = [(0,.01,.2,.035),(0,.2,.4,.055),(1,.01,.2,.035),
         (1,.2,.4,.055),(1,.4,.7,.08),(1,.7,1,.08),(2,1,1,.08),(3,.73,1,.0292)]
def leaf(k,s,f,l,h,a,b):
    d = floor(2/sqrt(h)*S-1)/S
    w = .895*(1-(1-b)**10/(1-.589*b))
    if k==0:
        g = floor(sqrt(f*l)*S-1)/S
        w -= g
        j, cost = 0, l
    elif k==1:
        g = round(S/sqrt(max(s*l,min(h,(.6*a)**(2/3)))))/S
        cost = (1-s)*l + min(u+.6*a*(3*g-g**3*u-d) for u in (s*l,h))
        j = 0
    else:
        M = 1 if k==2 else .73
        g = max(1+1e-9,round(S*M/max(s,min(M,.6*a)))/S)
        j = floor(log(g)*S-1)/S
        cost = l-s + min(u+.6*a*(1+j-g*u/M) for u in (s,M))
    x0,x1=a,1
    for _ in range(42):
        x=(x0+x1)/2
        if 2-w-d-log(x)+a/x>0: x0=x
        else: x1=x
    x = max(1e-9,round(S*x1)/S)
    n = ceil(-log(x)*S+1)/S
    def line(t): return (1-t)*w+(3-d)*t+(t-a)*n+(x-t)*(1-a/x)
    if max(line(a),line(1)) + 2e-10 <= cost:
        return "(.cell %d %d %d %d %d)"%tuple(round(S*i) for i in (d,x,n,g,j))

def band(idx, row):
    k,lo,hi,s=row
    fee = floor(2.4*s*log(1/s)*S-1)/S if k==0 else 0
    m="⟨%d,%d,%d,%d⟩"%(k,round(s*S),round((.73 if k==3 else 1)*S),round(fee*S))
    def split(l,h,a,b,depth=0):
        c=leaf(k,s,fee,l/S,h/S,a/S,b/S)
        if c: return (1,c)
        if depth>50: raise ValueError((idx,l,h,a,b))
        if h-l>2*(b-a):
            j=(l+h)//2
            A,B=split(l,j,a,b,depth+1),split(j,h,a,b,depth+1)
            return (A[0]+B[0],("left",j,A,B))
        j=(a+b)//2
        A,B=split(l,h,a,j,depth+1),split(l,h,j,b,depth+1)
        return (A[0]+B[0],("up",j,A,B))
    box=(round(lo*S),round(hi*S),round((.001 if lo>=.7 else 0)*S),S)
    tree=split(*box)
    def render(t):
        if t[0]==1: return t[1]
        k,j,A,B=t[1]
        return f"(.{k} {j}\n{render(A)}\n{render(B)})"
    print(idx,tree[0],box,flush=True)
    sections=[]
    def emit(t,box):
        l,h,a,b=box
        if t[0]>56:
            k,j,A,B=t[1]
            u,v=((l,j,a,b),(j,h,a,b)) if k=="left" else ((l,h,a,j),(l,h,j,b))
            return (k,j,emit(A,u),emit(B,v))
        name="part%d_%03d"%(idx,len(sections))
        box_str="⟨%d,%d,%d,%d⟩"%box
        sections.append([f"def {name} : Tree := {render(t)}",f"theorem {name}_ok : verify {m} {box_str} {name} = true := by decide +kernel",""])
        return name
    root=emit(tree,box)
    prefix=["import JointEntropy.PentZeroDefs","namespace JointEntropy.Grid.PentProjection.Zero","set_option maxRecDepth 8000","set_option maxHeartbeats 6000000",""]
    suffix=["end JointEntropy.Grid.PentProjection.Zero",""]
    mods=[]
    for start in range(0,len(sections),8):
        mod=f"PentZeroBand{idx}File{start//8:02d}"
        mods.append(mod)
        (ROOT/(mod+".lean")).write_text("\n".join(prefix+sum(sections[start:start+8],[])+suffix),encoding="utf8")
    def join(t):
        if isinstance(t,str):
            return [f"  exact ⟨{t}, {t}_ok, by decide +kernel⟩"]
        kind,j,a,b=t
        extra=" (by decide)" if kind=="up" else ""
        return [f"  apply Certified.{kind} {j}{extra}"]+join(a)+join(b)
    group=["import JointEntropy."+s for s in ["PentZeroApply"]+mods]
    group += ["","noncomputable section","open Real Set JointEntropy.Cross",
              "namespace JointEntropy.Grid.PentProjection.Zero","set_option maxHeartbeats 1000000",
              "variable {p L t v a b c u w D h x y z : ℝ}", "",
              f"theorem band{idx} : Certified {m} ⟨%d,%d,%d,%d⟩ := by"%box]
    (ROOT/f"PentZeroGroup{idx}.lean").write_text(chr(10).join(group+join(root)+[""]+suffix),encoding="utf8")
if __name__=="__main__":
    for i,row in enumerate(BANDS):
        band(i,row)
