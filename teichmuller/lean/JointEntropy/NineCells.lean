import JointEntropy.IntervalCover

/-! Fixed-point tests for both true breakpoints. Logarithm hints
are never trusted; I.log checks both endpoints. -/
namespace JointEntropy.Nine.Check
open JointEntropy.Cert

def logTwo : I :=
  (q 2000).log ⟨6931471805599453094 * 10^23,6931471805599453095 * 10^23,true⟩

def env (u w a D N B T : I) (h : List I) : Bool :=
  let z := q 2000*N
  let y := B.cap (z*a/((w-z)*D))
  let fee := q 12000*logTwo*N
  let left := w * (u/a).log (hint h 0) - fee
  let right := w * (u/(a+D*B)).log (hint h 1) - fee*(q 1000-B)
  let peak := w * (u/(a+D*y)).log (hint h 2) + z*y.log (hint h 3)
  u.pos && a.pos && D.pos && N.pos && z.lt w && B.le (q 1000) && (q 0).le T &&
    left.le T && right.le T && peak.le T

def knee (lo hi a D s x : I) (h : List I) : Bool :=
  let c := q 2000*logTwo
  let f := (q 1000-x).log (hint h 0) + c*x
  let m := q 1000-lo*(q 1000-x)
  let u := m*(c*x).exp
  let w := q 1506*m/x
  let Q := q 1506*hi*(q 1000-x)*f/x
  let T := s-hi*q 160*((q 1000/x).cap (q 12000*logTwo))-Q
  f.high.ok && env u.high w.high a D a (q 1000) T (h.drop 1)

def short (z p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one - one/p
  let Z := z.pow p (hint h 0)
  let V := (one+one/Z).pow g (hint h 1)
  let r := z/(q 770*q 12240)
  let R := (one+r.pow p (hint h 2)).pow (-g) (hint h 3)
  let s := q 415*q 12240*R*V/z - one/Z
  let H₂ := q 415/q 770*V*r.pow (p-one) (hint h 2)
  let H := ((one+Z.low).pow g.high (hint h 4)-one)/(Z.low*g.high)
  let L := ((one+Z.high).pow g.low (hint h 5)-one)/(Z.high*g.low)
  let a := (one-H).low
  let D := (q 585*V).low
  let J := H*(one+one/q 6000+q 1860*q 506)+q 5420*H₂
  Z.pos && g.low.pos && g.ok && H.ok && L.ok && V.ok &&
    knee L.low H.high a D (s-J) (one/(q 12000*logTwo)) (h.drop 6) &&
    knee L.low H.high a D (s-J) (q 500) (h.drop 11)

def tall (x p : I) (h : List I) : Bool :=
  let one := q 1000
  let F := q 1506
  let g := one - one/p
  let row := q 770*q 12240
  let r := (one/q 2300).cap (x.pow (one/p) (hint h 0) / row)
  let t := x / row.pow p (hint h 1)
  let X := (one + t).pow g (hint h 2)
  let Y := X / (one + x).pow g (hint h 3)
  let H := (X*r - t)/g
  let R := (one + one/x).pow (-g) (hint h 4)
  let H₂ := q 415*q 12240*(one-R)*X*r/g
  let a := (one-F*H).low
  let L := (one-q 1125*F*H).low
  let N := (L-q 841*H₂).low
  let D := (q 585*X+q 415*Y).low
  let s := q 415/q 770*X*x.low / (one+x.low).pow g (hint h 5) - t
  x.pos && a.ok && L.ok && N.ok && D.ok &&
    (q 841*H₂).lt (q 650*L) &&
    env (one+a.low) (F*(one+a.low)) a D N (q 250) s (h.drop 6) &&
    env (one+a.low) (F*(one+a.low)) a D L one s (h.drop 10)

end JointEntropy.Nine.Check



