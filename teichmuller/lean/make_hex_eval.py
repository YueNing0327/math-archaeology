"""Lean certificate emission for six-small.md; no results trusted from Python."""
from make_cells import S,I,q,HERE,one,head,zlit
from make_hex_geo import F,L,M,ROWS,zero,mx,blank
from HexReserveCells import C
import math,itertools,argparse
from functools import lru_cache
from fractions import Fraction
from math import log,exp
H=10**8
ZS=[750,1000,1100,1150,1180,1210,1230,1250,1270,1290,1310,1330,1350,1370,1400,1430,1500,1650,1900,2780]
KS=[2000,2400,3000,5000,7000,10000,12000]
def heights():
    p=I(7916330*10**36,7916331*10**36)
    gam=one-one/p
    for i,(l,r) in enumerate(zip(ZS,ZS[1:])):
        hh=[]
        z=I(q(l).lo,q(r).hi)
        Z=(z.log(hh)*p).exp()
        X=((one+one/Z).log(hh)*gam).exp()
        A=(((one+Z.low()).log(hh)*gam.high()).exp()-one)/(Z.low()*gam.high())
        B=(((one+Z.high()).log(hh)*gam.low()).exp()-one)/(Z.high()*gam.low())
        a=q(650)*q(11700)
        pay=a*gam+(a-one)*gam/(((one+Z).log(hh)*gam).exp()-one)
        yield i,((one-A)/A).lo*H//S,-(-((one-B)/B).hi*H//S),(q(350)*X).lo*H//S,pay.lo*H//S,hh
def tangents():
    coords={}
    for l,r in zip(KS,KS[1:]):
        x=q((l+r)//2)
        c=q(2000)*C
        h=[]
        f=(one-one/x).log(h)+c/x
        for t in (l,r):
            k=q(t)
            K=(-c/x).exp()*(x+(one+c/x)*(k-x))
            W=(x-one)*f+(f+one/x-c*(x-one)/(x*x))*(k-x)
            coords.setdefault(t,[]).append((K,W,h[0]))
    coords[12000].append((q(12000)-q(2000)*C,q(2000)*C-one,blank))
    for k,v in coords.items():
        yield k,min(a.lo for a,b,h in v)*H//S,max(-(-b.hi*H//S) for a,b,h in v),[h for a,b,h in v]
@lru_cache(None)
def options(m,b):
    return [(i,R,x,y) for i,(t,u,R,x,y) in enumerate(ROWS) if t==m and b==u]
@lru_cache(200000)
def price(k,K,g,D,w):
    def term(j):
        x=j*g*k+w
        return (x*log(x/(g*K)) if x>0 else 0)-j*g*k*log(j)-w
    return max(term(1),term(2.0472))
@lru_cache(200000)
def duel(k,K,g,D,R,v,low):
    if low: return price(k,K,g,D,v+R)-8.69*g+R*log(.015),0
    def cost(q):
        w=R+q/H
        return price(k,K,g,D,v-q/H)+(w*(log(w/(D*K))-1) if w else 0),q
    return min(cost(round(2*g*H)),cost(round(H*max(0,min(2*g,(D*(k*2.0472*g+v)-R*g)/(g+D))))))
def best(g,d,a,k,K,W,n,m,band,low):
    k,K,W,n,g,d,a=k/1000,K/H,W/H,n/1000,g/H,d/H,a/H
    def cost(row):
        i,R,x,y=row
        v=0 if m<0 else 1-R+m/10000
        N=(1+n)*g
        penalty=R*log(.157) if R<=.157*N else .157*N+R*(log(R/N)-1)
        fee,q0=duel(k,K,g,(1+g)*d,R,v,low)
        return (2.157+2.0472*W-a+((9-n)*x+n*y)/9000+penalty+fee+(.038 if m>=0 else 0),i,q0)
    return min(map(cost,options(m,band)))
def cases():
    for i,l,r,d,a,_ in heights():
        for j,g in enumerate([l,r]):
            for k,K,W,_ in tangents():
                for n,m,b,low in itertools.product([0,min(k-1000,9000)],[-10000,0,5000,10472],range(3),[False,True]):
                    args=(g,d,a,k,K,W,n,m,b,low)
                    yield (i,j),args,best(*args)

def tick(n): return I(n*(S//H),n*(S//H))
def guess(h):
    if h==blank:return "q 0"
    return f"guess {zlit(h[0])} {zlit(h[1])}"
def hints(h): return "["+",".join(map(guess,h))+"]"
def ticket(args,choice):
    g,d,a,k,K,W,n,m,band,low=args
    margin,i,w=choice
    assert margin<0, (args,choice)
    j,b,r,x,y=ROWS[i]
    R=q(r*1000)
    assert b==band and j==m and 0<=w<=2*g
    g,d,a,k,K,W,n,w=tick(g),tick(d),tick(a),q(k),tick(K),tick(W),q(n),tick(w)
    D=(one+g)*d
    v=zero if m<0 else one-R+q(m)/q(10000)
    N=(one+n)*g
    hh=[]
    if R.hi<=(q(157)*N).lo:hh.append(blank)
    else:(R/N).log(hh)
    z=v+R if low else v-w
    def push(t,u):
        if t.lo==t.hi==0:hh.append(blank)
        else:(t/u).log(hh)
    push(g*k+z,g*K)
    push(F*g*k+z,g*K)
    if not low:push(w+R,D*K)
    while hh and hh[-1]==blank: hh.pop()
    return f"⟨{i},{choice[2]},{hints(hh)}⟩"

def emit_nodes(where):
    code=head().replace("IntervalCover","HexEvalTest").replace("make_cells.py","make_hex_eval.py").replace(
        "namespace JointEntropy.Cert","namespace JointEntropy.Hex.Eval.Check\nopen JointEntropy.Cert")
    end="end JointEntropy.Hex.Eval.Check\n"
    imports=""
    for l,items in itertools.groupby(cases(),key=lambda t:t[0]):
        i,j=l
        body=code
        for k,entries in itertools.groupby(items,key=lambda t:t[1][3]):
            lines=[]
            for _,args,choice in entries:lines.append(ticket(args,choice))
            assert len(lines)==48
            g,d,a,_,K,W=args[:6]
            name=f'cert_{i}_{j}_{k}'
            body+=f"private def {name}Data : List Ticket :=\n  ["+",\n   ".join(lines)+"]\n\n"
            body+=f"theorem {name} : ∃ e, node (tick {g}) (tick {d}) (tick {a}) (q {k}) (tick {K}) (tick {W}) e = true :=\n  ⟨{name}Data, by decide +kernel⟩\n\n"
        name='CellsHexEval'+str(i*2+j)
        (where/(name+'.lean')).write_text(body+end,encoding='utf8')
        imports+='import JointEntropy.'+name+'\n'
    (where/'CellsHexEval.lean').write_text(imports,encoding='utf8')

def series(where):
    th=list(tangents())
    ks={k:(K,W,h) for k,K,W,h in th}
    def num(k):return str(k//1000) if k%1000==0 else str(k/1000)
    def nod(k):return f'Node g d a {num(k)} (({ks[k][0]} : ℤ)/100000000) (({ks[k][1]} : ℤ)/100000000)'
    c="""import JointEntropy.HexEvalTangent
import JointEntropy.HexEvalNode
import JointEntropy.HexEvalHeight

/-! One common rounded pair at each break suffices to test the
tangents from both sides. There is no rounding of the input k. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert Set

private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

def series (g d a : I) : Prop :=
"""
    c+=' ∧\n'.join(f"  (∃ e, node g d a (q {k}) (tick {K}) (tick {W}) e = true)" for k,K,W,h in th)
    c+="\n\n"
    for j,(l,r) in enumerate(zip(KS,KS[1:])):
        x=(l+r)//2
        h=guess(ks[l][2][-1])
        c+=f"""private theorem bridge{j} {{g d a : ℝ}} (hg : 0<g) (hd : 0<d)
    (ha : {nod(l)}) (hb : {nod(r)}) :
    Settled g d a {num(l)} {num(r)} := by
  have hx : (q {x}).Holds {num(x)} := by convert holds_q {x} using 1; norm_num
  have hl : (q {l}).Holds {num(l)} := by convert holds_q {l} using 1; norm_num
  have hr : (q {r}).Holds {num(r)} := by convert holds_q {r} using 1; norm_num
  exact slab (x := {num(x)}) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
"""
        for t,arg in [(l,'ha'),(r,'hb')]:
            K,W,_=ks[t]
            c+=f"    (node_tangent (h := {h}) hg hd hx {'hl' if t==l else 'hr'} (tick_holds {K}) (tick_holds {W}) (by decide +kernel) {arg})\n"
        c+="\n"

    c+="""
set_option maxHeartbeats 800000 in
theorem series.clears (safe : ∀ j, (row j).Safe)
    {G D S : I} {g d a : ℝ} (hg : G.Holds g) (hd : D.Holds d) (ha : S.Holds a)
    (h : series G D S) : 0<g ∧ Cleared g d a := by
"""
    c+="  obtain ⟨"+",".join(f"⟨e{i},h{i}⟩" for i in range(len(th)))+"⟩ := h\n"
    for i,(k,K,W,_) in enumerate(th):
        c+=f"  have k{i} : (q {k}).Holds {num(k)} := by convert holds_q {k} using 1; norm_num\n"
        c+=f"  obtain ⟨{'hg₀,hd₀' if i==0 else '_,_'},p{i}⟩ := node_sound safe hg hd ha k{i} (tick_holds {K}) (tick_holds {W}) h{i}\n"
    c+="  refine ⟨hg₀,?_⟩\n  intro s k n m hk hn hnk hm\n"
    for i,k in enumerate(KS[1:]):
        c+=f"  rcases le_total k {num(k)} with hu|hk\n  · exact bridge{i} hg₀ hd₀ p{i} p{i+1} s ⟨hk,hu⟩ hn hnk hm\n"
    c+=f"""  exact beyond hg₀.le hd₀.le
    (node_finish hg₀ hd₀ (tick_holds {K}) (tick_holds {W}) (by decide +kernel) p{i+1})
    s hk hn hnk hm

end JointEntropy.Hex.Eval.Check
"""
    (where/'HexEvalSeries.lean').write_text(c,encoding='utf8')

def final_cover(where):
    c="""import JointEntropy.HexEvalSeries
import JointEntropy.HexEvalEnergy
import JointEntropy.HexEvalIncome
import JointEntropy.CellsHexGeo
import JointEntropy.CellsHexEval

/-! Both evaluation grids carry their Lean proofs. All variables not
among the sampled vertices have already been interpolated or bounded. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert Set
open JointEntropy.Hex.Check (exponents)
private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

variable {z p b : ℝ}
private theorem part {l r i j d a : ℤ} {h : List I}
    (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hz : 0 < z)
    (hb : b ∈ Ioc (0:ℝ) 1) (h₁ : series (tick i) (tick d) (tick a))
    (h₂ : series (tick j) (tick d) (tick a))
    (ht : gains (bounds l r) exponents (tick i) (tick j) (tick d) (tick a) h = true)
    (hc : z ∈ Icc ((l:ℝ)/1000) ((r:ℝ)/1000)) : Energy p z b := by
  have hpe : exponents.Holds p := by
    intro _
    norm_num [exponents,v,Cert.S]
    constructor <;> linarith only [hp.1,hp.2]
  obtain ⟨hp₀,hg,hd,ha⟩ := gains_sound (bounds_holds hc) hpe (tick_holds i)
    (tick_holds j) (tick_holds d) (tick_holds a) (by linarith only [hp.1]) hz ht
  obtain ⟨hi,hi'⟩ := h₁.clears safe_row (tick_holds i) (tick_holds d) (tick_holds a)
  obtain ⟨_,hj⟩ := h₂.clears safe_row (tick_holds j) (tick_holds d) (tick_holds a)
  intro n u y ℓ k hn
  exact energy_of_scene hp₀ hb (height hi.le hg hd ha hi' hj) hn

"""
    for i,l,r,d,a,h in heights():
        for j,t in enumerate((l,r)):
            c+=f"private theorem bank_{i}_{j} : series (tick {t}) (tick {d}) (tick {a}) :=\n  ⟨"+",".join(f'cert_{i}_{j}_{k}' for k in KS)+"⟩\n\n"

    c+="""set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem short_window (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : ShortWindow p := by
  intro z b hz hb n u y ℓ k hn
  have hz' : 0 < z := by linarith only [hz.1]
  have hl := hz.1.le
"""
    for i,l,r,d,a,h in heights():
        start,end=ZS[i:i+2]
        if end<ZS[-1]:c+=f"  rcases le_total z ({end}/1000) with hu|hl\n"
        else:c+="  have hu := hz.2\n"
        c+=f"""  · refine part (l := {start}) (r := {end}) (h := {hints(h)})
      hp hz' hb bank_{i}_0 bank_{i}_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
"""
    c+="\nend JointEntropy.Hex.Eval.Check\n"
    (where/'HexEvalWindow.lean').write_text(c,encoding='utf8')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--staging',action='store_true')
    args=parser.parse_args()
    where=HERE.parent/'.build/budget/JointEntropy' if args.staging else HERE
    emit_nodes(where)
    series(where)
    final_cover(where)
