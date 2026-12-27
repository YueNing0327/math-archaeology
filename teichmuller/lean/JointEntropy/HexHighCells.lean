import JointEntropy.HexCheckDefs

namespace JointEntropy.Hex.Check
open JointEntropy.Cert

def permit (a a₀ D s L l r W C d : I) (h : List I) : Bool :=
  let md := (hint h 0).low
  let mg := (hint h 1).low
  let k₀ := (hint h 2).low
  let k := if k₀.pos then k₀ else L
  let e := (hint h 3).low
  let g := (hint h 4).low
  let N := (L-C*W+d*((q 300*W).cap (l*md))).low
  witness a a₀ D s L N k md mg e g l r (h.drop 5)

def choose (a a₀ D s L l r T W x : I) (tag : ℤ) (h : List I) : Bool :=
  let fine (Q C d : ℤ) :=
    (q 1000).le (q Q*x) && permit a a₀ D s L l r T (q C) (q d) h
  if tag = 0 then permit a a₀ D s L l r T (q 623) (q 690) h
  else if tag = 1 then fine 2000 509 550
  else if tag = 2 then fine 2500 535 570
  else if tag = 3 then fine 3000 554 580
  else if tag = 4 then fine 3500 570 580
  else if tag = 5 then fine 4000 580 590
  else if tag = 6 then fine 5000 595 610
  else permit a a₀ D s L l r W (q 974) (q 400) h

def highTest (l r z p : I) (h : List I) : Bool :=
  let η := (hint h 0).low
  let tag := (hint h 1).lo / 10^28
  let one := q 1000
  let A := q 11700
  let α := q 650
  let g := one-one/p
  let τ := (one/z).pow p (hint h 2)
  let X := (one+τ).pow g (hint h 3)
  let H := (X/z-τ)/g
  let a := (one-H).low
  let a₀ := (one-face*H).low
  let L := (one-(one+unitRho)*face*H).low
  let T := α*A*X/z
  H.ok && a.ok && a₀.ok && L.ok && (if η.pos then
    let x := (η*A/z).pow p (hint h 4)
    let W := T*(one-(one+one/x).pow (-g) (hint h 5))/g
    let D := (q 350*X+α*(X/(one+x).pow g (hint h 6))).low
    let s := (α*X*x.low/(η*(one+x.low).pow g (hint h 7))-τ).low
    (q 3000).le (η*A) && x.pos && D.ok && s.ok &&
      choose a a₀ D s L l r T W x tag (h.drop 8)
  else
    let D := (q 350*X).low
    let s := (T-τ).low
    D.ok && s.ok && permit a a₀ D s L l r (q 0) (q 974) (q 400) (h.drop 4))

end JointEntropy.Hex.Check
