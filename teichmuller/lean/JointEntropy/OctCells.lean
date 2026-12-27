import JointEntropy.NineCheckEnv

namespace JointEntropy.Oct.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo env)
def knee (lo hi a D s x : I) (h : List I) : Bool :=
  let c := q 2000*logTwo
  let f := (q 1000-x).log (hint h 0) + c*x
  let m := q 1000-lo*(q 1000-x)
  let u := m*(c*x).exp
  let w := q 1613*m/x
  let Q := q 1613*hi*(q 1000-x)*f/x
  let T := s-q 6*hi-hi*q 270*((q 1000/x).cap (q 12000*logTwo))-Q
  f.high.ok && env u.high w.high a D a (q 1000) T (h.drop 1)

def short (z p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one - one/p
  let Z := z.pow p (hint h 0)
  let V := (one+one/Z).pow g (hint h 1)
  let r := z/(q 695*q 11630)
  let R := (one+r.pow p (hint h 2)).pow (-g) (hint h 3)
  let s := q 550*q 11630*R*V/z - one/Z
  let H₂ := q 550/q 695*V*r.pow (p-one) (hint h 2)
  let H := ((one+Z.low).pow g.high (hint h 4)-one)/(Z.low*g.high)
  let L := ((one+Z.high).pow g.low (hint h 5)-one)/(Z.high*g.low)
  let a := (one-H).low
  let D := (q 450*V).low
  let J := H*(one+one/q 6000+q 1860*q 613)+q 5700*H₂
  Z.pos && g.low.pos && g.ok && H.ok && L.ok && V.ok &&
    knee L.low H.high a D (s-J) (one/(q 12000*logTwo)) (h.drop 6) &&
    knee L.low H.high a D (s-J) (q 500) (h.drop 11)

def tall (x p : I) (h : List I) : Bool :=
  let one := q 1000
  let F := q 1613
  let g := one - one/p
  let row := q 695*q 11630
  let r := (one/q 2500).cap (x.pow (one/p) (hint h 0) / row)
  let t := x / row.pow p (hint h 1)
  let X := (one + t).pow g (hint h 2)
  let Y := X / (one + x).pow g (hint h 3)
  let H := (X*r - t)/g
  let R := (one + one/x).pow (-g) (hint h 4)
  let H₂ := q 550*q 11630*(one-R)*X*r/g
  let a := (one-F*H).low
  let L := (one-q 1125*F*H).low
  let N := (L-q 890*H₂).low
  let D := (q 450*X+q 550*Y).low
  let s := q 550/q 695*X*x.low / (one+x.low).pow g (hint h 5) - t
  x.pos && a.ok && L.ok && N.ok && D.ok &&
    N.pos && (F*(one+a.low)*((one+a.low)/a).log (hint h 6)-q 12000*logTwo*N).le s &&
    env (one+a.low) (F*(one+a.low)) a D L one s (h.drop 7)

end JointEntropy.Oct.Check





