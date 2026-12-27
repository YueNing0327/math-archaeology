"""Untrusted integer hints for reflected moments. The Lean kernel checks all powers."""
from pathlib import Path
from math import floor,ceil
D=10**12
def tip(l,u,k):
    x,y=l/D,u/D
    a=max(0,floor(D*x**(109/17 if x<=1 else 141/22))-4);b=ceil(D*y**(141/22 if y<=1 else 109/17))+4
    za=a/D;zb=b/D;w=1.1 if k=="square" else 1
    e=1+w*x**3*za;f=1+w*y**3*zb
    if k=="share":
        c=d=0;lo=(1+za*x)/f;hi=(1+zb*y)/e
    else:
        c=floor(D*e**(8/9))-10;d=ceil(D*f**(17/19))+10
        lo,hi=((1+za)*D/d,(1+zb)*D/c) if k=="mass" else (x*D/d,y*D/c)
    return f"(.tip ⟨{a},{b},{c},{d}⟩)",lo*(y-x),hi*(y-x)
def tree(l,u,k,n):
    if n==1:return tip(l,u,k)
    m=(l+u)//2; x,a,b=tree(l,m,k,n//2); y,c,d=tree(m,u,k,n//2)
    return "(.pair\n"+x+"\n"+y+")",a+c,b+d
def header(d):return ["import JointEntropy.PentCreditMoment"+n for n in d]+["namespace JointEntropy.PentCredit","set_option maxRecDepth 32768","set_option maxHeartbeats 12000000"]
def emit(n,a):Path("JointEntropy/PentCreditMoment"+n+".lean").write_text("\n".join(a+["end JointEntropy.PentCredit",""]),encoding="utf-8")
deps=[];agg=[]
for k,U,count in [("mass",D,16),("share",D,16),("square",D*3//2,2)]:
    A=B=0; names=[]
    for i in range(count):
        if i%4==0:lines=header(["Tree"])
        l=U*i//count;u=U*(i+1)//count;name=k+str(i);names.append(name)
        t,lo,hi=tree(l,u,k,128);a=floor(lo*D)-5;b=ceil(hi*D)+5;A+=a;B+=b
        lines.extend([f"private def {name}Data : MTree :=",t,f"theorem {name} : Checked .{k} {l} {u} {a} {b} := Checked.leaf {name}Data (by decide) (by decide +kernel)"])
        if i%4==3 or i+1==count:
            key="Part"+str(len(deps));deps.append(key);emit(key,lines)
    while len(names)>1:names=[f"(Checked.join {a} {b})" for a,b in zip(names[::2],names[1::2])]
    print(k,A,B);agg.append(f"theorem {k}Check : Checked .{k} 0 {U} {A} {B} := by\n  have h := {names[0]}\n  exact h")
emit("Total",header(deps)+agg)
