import JointEntropy.CrossBoxDefs

/-! Rational checker for high-scalar (6). No nonlinear optimization
is performed outside the prover. The two endpoint cases j=0 and j=1
each use both ranges for the multiplier. -/
namespace JointEntropy.Cross.Check
open JointEntropy.Cert

def mx (x y : I) := -((-x).cap (-y))
def third := q 1000/q 6000
def tiny := q 1000/q 64000
def gam := q 121000 / q 131000
def pow13 (x : I) :=
  let y := x*x
  let z := y*y
  z*z*z*x

def omegaI (a : I) :=
  let u := q 1000-a
  gam*(q 1000-q 10000*(pow13 u*u)/(q 1000+q 9000*u))
def hLow (l a : I) :=
  let t := a.cap third
  gam*(q 1000-pow13 (q 1000-t)*(q 1000-t/q 10000))-l*t
def hTop (l cap a : I) :=
  if a.le third then cap.cap (omegaI a-l*a) else if third.lt a then cap else ⟨0,0,false⟩
def uLow (s : I) :=
  let x := q 1000-s
  (q 300).cap (q 3000*(x*x)/q 4000)

def paid (B R a r c : I) :=
  ((q 0).le r && (c.le (q 0) || (c*c).le (q 4000*a*r))) ||
  (a.le (r*B*B) && c.le (a/B+B*r)) ||
  ((r*R*R).le a && c.le (a/R+R*r))

def test (j l cap B R s a : I) (_h : List I) :=
  let u := mx (mx s.low a.low) tiny
  let v := s.high
  let x := a.low
  let y := a.high.cap v
  let t := hTop l cap y
  let f := hLow l x
  let base := (q 1000-u)*t+(q 3000-u)*y-mx (q 0) (u-y)*uLow v
  let r := q 850+x/v+j*(f+q 300-omegaI v+l*x)
  let e := mx (q 0) (v+j*R+t/l-q 1000)/q 4000
  s.ok && a.ok && (q 0).le a && s.le (q 1000) &&
    (v.lt tiny || v.lt x ||
      (paid B R x r base &&
        paid B R x (r-j*e*l) (base+e*(l*(v-q 1000)+t))))

end JointEntropy.Cross.Check
