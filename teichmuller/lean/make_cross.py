"""Generate subdivisions for high-scalar.md (1), not proof values.
Only the proposed splits are saved. Lean checks the full closed rectangles
including their common edges, using signed fixed-point arithmetic.
"""
import argparse
from make_cells import HERE,count,head,certify
from functools import lru_cache

@lru_cache(None)
def upper(x):
    return 121/131*(1-10*(1-x)**14/(1+9*(1-x)))

@lru_cache(None)
def lower(l,x):
    x=min(x,1/6)
    return 121/131*(1-(1-x)**13*(1-x/10))-l*x

def margin(J,sl,sr,al,ar):
    j,l,C,B,R=J
    if sr<1/64 or sr<al:return 2
    s0,a1=max(sl,al,1/64),min(ar,sr)
    f=lower(l,al)
    t=min(C,upper(a1)-l*a1) if a1<=1/6 else C
    c=(1-s0)*t+(3-s0)*a1-max(0,s0-a1)*min(.3,3*(1-sr)**2/4)
    r=.85+al/sr+j*(f+.30-upper(sr)+l*al)
    e=max(0,sr+j*R+t/l-1)/4
    def paid(C,r):
        if r*B*B>=al:return al/B+r*B-C
        if r*R*R<=al:return al/R+r*R-C
        return 2*(al*r)**.5-C
    return min(paid(c,r),paid(c+e*(l*(sr-1)+t),r-j*e*l))

def tree(J,sl,sr,al,ar,d=0):
    if margin(J,sl,sr,al,ar)>1.e-10:return []
    if d>40:raise ArithmeticError(J,sl,sr,al,ar)
    sm,am=(sl+sr)/2,(al+ar)/2
    splits=[[(sl,sm,al,ar),(sm,sr,al,ar)],[(sl,sr,al,am),(sl,sr,am,ar)]]
    def score(pair):
        a,b=(margin(J,*c) for c in pair)
        return min(a,.001)+min(b,.001)+0.25*min(a,b)
    if sr-sl>(ar-al)*32:i=0
    elif ar-al>(sr-sl)*32:i=1
    else:i=max([0,1],key=lambda k:score(splits[k]))
    return (['splitZ','splitP'][i],*(tree(J,*b,d+1) for b in splits[i]))

def tables():
    for j in range(2):
        for t,(l,C,B,R) in enumerate([(1,.68,1/16,.5),(.83,.71,.5,.71)]):
            f=f"(test (q {1000*j}) (q {round(l*1000)}) (q {round(C*1000)}) "+("(q 1000/q 16000) (q 500))" if t==0 else "(q 500) (q 710))")
            yield f"high_{j}_{t}",f,tree((j,l,C,B,R),0,1,0,1)

def emit(where):
    code=head().split("private def guess")[0].replace("IntervalCover","CrossCheckDefs").replace(
        "make_cells.py","make_cross.py").replace("namespace JointEntropy.Cert",
        "namespace JointEntropy.Cross.Check\nopen JointEntropy.Cert")
    end="end JointEntropy.Cross.Check\n"
    files=[]
    total=0
    main=""
    def go(t,name,f,s,a):
        nonlocal main,total
        if count(t)<=256:
            if not files or total+count(t)>280:
                files.append(code)
                total=0
            files[-1]+=certify(t,name,f,s,a)
            total+=count(t)
            return
        for way,child in zip(['left','right'],t[1:]):
            ss,aa=(s+'.'+way,a) if t[0]=='splitZ' else (s,a+'.'+way)
            go(child,name+'_'+way,f,ss,aa)
        main+=f"theorem {name} : Covered {f} {s} {a} :=\n  Covered.{t[0]} {name}_left {name}_right\n\n"
    for name,f,t in tables():
        print(name,count(t))
        go(t,name,f,"(bounds 0 1000)","(bounds 0 1000)")
    imports=''
    for i,c in enumerate(files):
        (where/f"CellsCross{i}.lean").write_text(c+end,encoding="utf8")
        imports+=f"import JointEntropy.CellsCross{i}\n"
    print(len(files))
    (where/"CellsCross.lean").write_text(imports+"\nnamespace JointEntropy.Cross.Check\nopen JointEntropy.Cert\n\n"+main+end,encoding="utf8")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('--staging',action="store_true")
    opts=parser.parse_args()
    emit(HERE.parent/'.build/budget/JointEntropy' if opts.staging else HERE)

