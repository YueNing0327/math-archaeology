import JointEntropy.SeptCells

/-! Each leaf proposes a cutoff and an optional good-row credit.
Both use exact fixed-point lower endpoints. -/
namespace JointEntropy.Sept.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo)

def crest (a D s L l r g : I) (h : List I) : Bool :=
  let u := q 1000+a
  let w := q 1776*u
  let k := q 2000*L
  let root := k*(a+g)/((w-k)*(D-g))
  let y := if D.le g then r else -((-l).cap (-(r.cap root)))
  let q₀ := D*y+(q 1000-y)*g
  (D.le g || g.lt D) &&
    (w*(u/(a+q₀)).log (hint h 0) + k*y.log (hint h 1)).le s

def plain (a D s L N l r : I) (h : List I) : Bool :=
  let A := q 12000*logTwo
  let u := q 1000+a
  let w := q 1776*u
  let f := w*(u/(a+D*l)).log (hint h 0)
  let t := w*(u/(a+D*r)).log (hint h 1)
  (f-A*L*(q 1000-l)).le s && (t-A*L*(q 1000-r)).le s &&
    (f-A*N).le s && crest a D s L l r (q 0) (h.drop 2)

def credit (a D s L N l r e : I) (h : List I) : Bool :=
  let F := q 1776
  let one := q 1000
  let ρ := one/(q 12000*logTwo)
  let cap₁ := (L.cap (N/(one-l))+q 2000*ρ*L*l.log (hint h 0)/(one-l))/(one+q 2000*ρ)
  let cap₂ := a*(one+D*l/a).log (hint h 1)/(one-l)
  let g := e/F*(one-e/(q 2000*F*a))
  l.pos && e.pos && e.le cap₁ && e.le (F*a) && e.le cap₂ &&
    crest a D s L l r g (h.drop 2)

def window (a D s L N l r e : I) (h : List I) : Bool :=
  a.pos && D.pos && s.pos && L.pos && N.pos &&
    (q 2000*L).lt (q 1776*(q 1000+a)) &&
    (if e.pos then credit a D s L N l r e h else plain a D s L N l r h)

def tall (l r z p : I) (h : List I) : Bool :=
  let η := (hint h 0).low
  let e := (hint h 1).low
  let one := q 1000
  let A := q 11140
  let α := q 700
  let g := one-one/p
  let τ := (one/z).pow p (hint h 2)
  let X := (one+τ).pow g (hint h 3)
  let H := (X/z-τ)/g
  let a := (one-q 1776*H).low
  let L := (one-q 1125*q 1776*H).low
  if η.pos then
    let x := (η*A/z).pow p (hint h 4)
    let R := (one+one/x).pow (-g) (hint h 5)
    let H₂ := α*A*(one-R)*X/(g*z)
    let D := (q 300*X+α*(X/(one+x).pow g (hint h 6))).low
    let s := (α*X*x.low/(η*(one+x.low).pow g (hint h 7))-τ).low
    let N := (L-q 900*H₂).low
    x.pos && window a D s L N l r e (h.drop 8)
  else
    window a (q 300*X).low (α*A*X/z-τ).low L L l r e (h.drop 4)

end JointEntropy.Sept.Check
