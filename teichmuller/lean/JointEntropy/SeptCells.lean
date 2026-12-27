import JointEntropy.NineCheckEnv
import JointEntropy.SeptDefs

namespace JointEntropy.Sept.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (env logTwo)

def linear (w k a d T : I) (h : List I) : Bool :=
  let y := (q 1000).cap (q 2000*a/(k*d))
  let left := w-k*a-a*(q 12000*logTwo)
  let right := w-k*(a+d)
  let peak := w-k*(a+d*y)+q 2000*a*y.log (hint h 0)
  a.pos && k.pos && d.pos && left.le T && right.le T && peak.le T

def endTest (lo hi a d s x j : I) (h : List I) : Bool :=
  let one := q 1000
  let cx := q 2000*logTwo*x
  let f := (one-x).log (hint h 0) + cx
  let m := one-lo*(one-x)
  let u := m*cx.exp
  let w := q 1776*m/x
  let k := q 1776/(x*cx.exp)
  let J := hi*(one+one/q 6000+q 1860*q 776+j+q 25+q 1776*(one-x)*f/x)
  let T := s-J
  f.ok && w.ok && u.ok && k.ok && (q 0).le T &&
    linear w.high k.low a d T (h.drop 1) &&
    env u.high w.high a d a one (T+q 200*lo) (h.drop 2)

def short (z p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one-one/p
  let Z := z.pow p (hint h 0)
  let X := (one+one/Z).pow g (hint h 1)
  let s := q 700*q 11140*X/z-one/Z
  let H := ((one+Z.low).pow g.high (hint h 2)-one)/(Z.low*g.high)
  let L := ((one+Z.high).pow g.low (hint h 3)-one)/(Z.high*g.low)
  let a := (one-H).low
  let d := (q 300*X).low
  Z.pos && g.low.pos && g.ok && H.ok && L.ok && X.ok &&
    endTest L.low H.high a d s (one/(one+q 12000*logTwo)) (q 3334) (h.drop 4) &&
    endTest L.low H.high a d s (q 500) (q 112) (h.drop 10)

end JointEntropy.Sept.Check
