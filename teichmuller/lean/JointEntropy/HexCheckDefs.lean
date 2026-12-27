import JointEntropy.HexKernelDefs
import JointEntropy.HexWindowDefs
import JointEntropy.NineCheckEnv

namespace JointEntropy.Hex.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo)

def face : I := q 20472 / q 10000
def unitRho : I := q 157 / (q 2000 * logTwo)
def eqI (a b : I) := a.le b && b.le a

def branch (F a D s L N k g l r : I) (h : List I) : Bool :=
  let one := q 1000
  let u := one+a
  let w := F*u
  let t := q 2000*k
  let root := t*(a+g)/((w-t)*(D-g))
  let y := if w.le t || D.le g then r else -((-l).cap (-(r.cap root)))
  let q₀ := D*y+(one-y)*g
  let peak := w*(u/(a+q₀)).log (hint h 0)+t*y.log (hint h 1)
  let left := w*(u/(a+D*l)).log (hint h 2)
  let right := w*(u/(a+D*r)).log (hint h 3)
  (w.le t || D.le g || (t.lt w && g.lt D)) && peak.le s &&
    (g.pos || ((left-L/unitRho*(one-l)).le s && (right-L/unitRho*(one-r)).le s &&
      (left-N/unitRho).le s))

def witness (a a₀ D s L N k md mg e g l r : I) (h : List I) : Bool :=
  let one := q 1000
  let zero := q 0
  let ln := l.log (hint h 0)
  let pay := a*(one-(-(r*e/(face*a))).exp)
  let cap := a₀*(one+D*l/a₀).log (hint h 1)
  let pool := (L.cap (N/(one-l))+q 2000*unitRho*k*ln/(one-l))/(one+q 2000*unitRho)
  a.pos && a₀.pos && D.pos && L.pos && N.pos && k.pos &&
    zero.le mg && ((eqI md mg && mg.le (q 320)) || (eqI md zero && mg.le (q 115))) &&
    (k.le L || (l.pos && ((k-L)*(-ln)).le (mg*(one-l)))) &&
    zero.le e && e.le (face*a) && zero.le g && g.le (q 500) &&
    ((eqI e zero && eqI g zero) || (l.pos && l.lt one && e.le pool && (r*g).le pay)) &&
    ((one-l)*mg+l*md+e*(one-l)).le cap &&
    branch face a D s L N k g l r (h.drop 2) &&
    (eqI md zero || branch one a D (s-q 2000*md) L N k g l r (h.drop 6))

end JointEntropy.Hex.Check
