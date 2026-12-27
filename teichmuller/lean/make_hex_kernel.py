"""Dyadic partitions for the entropy/variance kernels. Hints only."""
from make_cells import HERE, S, HINT, I, q, one, certify, count
from make_nine import split
import argparse

TABLE = [(0,623,690),(2000,509,550),(2500,535,570),(3000,554,580),
         (3500,570,580),(4000,580,590),(5000,595,610),(-1,974,400)]

def test(i,u,p,h):
    cap,a,d=TABLE[i]
    Q,C,D=q(cap),q(a),q(d)
    g=one-one/p
    r=one-u
    H=(-u)*u.log(h)
    J=u*r
    pay=min((q(2000)*(C*H)).lo,(q(2000)*((C-D*q(300))*H+q(300)*J)).lo)
    lr=r.log(h)
    X=(lr*p).exp()
    if cap<0:
        return (g*r*(one-X)).hi<=pay
    if cap>0 and ((one+Q)*(lr*(p/(one+g))).exp()).hi<=(one+Q*X).lo:
        charge=((one+Q*X).log(h)*-g).exp()-((one+Q).log(h)*-g).exp()
    else:
        t=one-(lr*((p-one)/(one+g))).exp()
        charge=t*((t/(one-X)).log(h)*g).exp()
    return (r*charge).hi<=pay

def generate(emit):
    sets=[]
    p=I(7916330*S//10**6,7916331*S//10**6)
    for i,triple in enumerate(TABLE):
        t=split(lambda u,p,h:test(i,u,p,h),I(S//1000,9*S//10),p)
        print(triple,count(t))
        sets.append(t)

    if not emit:
        return
    header="""import JointEntropy.HexKernelDefs

/-! six-height-dual: binary subdivisions and verified log hints only. -/
namespace JointEntropy.Hex.Check
open JointEntropy.Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

"""
    batches=[""]
    proofs=[]
    total=0
    def visit(t,name,f,z):
        nonlocal total
        if count(t)<=100:
            if count(t)+total>180:
                batches.append("")
                total=0
            total+=count(t)
            batches[-1]+=certify(t,name,f,z,"exponents")
        else:
            visit(t[1],name+"_l",f,z+".left")
            visit(t[2],name+"_r",f,z+".right")
            proofs.append(f"theorem {name} : Covered {f} {z} exponents :=\n  Covered.splitZ {name}_l {name}_r\n")
    for i,t in enumerate(sets):
        Q,C,d=TABLE[i]
        visit(t,f"table_{i}",f"(kernelTest {'true' if Q<0 else 'false'} (q {max(0,Q)}) (q {C}) (q {d}))","(bounds 1 900)")
    imports=[]
    for i,batch in enumerate(batches):
        name=f"CellsHexKernel{i}"
        (HERE/(name+".lean")).write_text(header+batch+"end JointEntropy.Hex.Check\n",encoding="utf8")
        imports.append("import JointEntropy."+name)
    (HERE/"CellsHexKernel.lean").write_text("\n".join(imports)+"\n\nnamespace JointEntropy.Hex.Check\nopen JointEntropy.Cert\n\n"+"\n".join(proofs)+"\nend JointEntropy.Hex.Check\n",encoding="utf8")
    print(len(batches),"batches")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--emit",action="store_true")
    generate(parser.parse_args().emit)
