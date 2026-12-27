import JointEntropy.NineCells

/-! Fixed-point checks for six-normal §5 (6), evaluated at opposite
endpoints of a closed interval. The envelope slope and affine value
simplify exactly on the plateau, so the evaluation does not require
any further cuts at a splice. -/

namespace JointEntropy.Hex.ReserveMid
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo)

def maxI (x y : I) := -((-x).cap (-y))
def logJ := (q 1000+q 535).log ⟨42853038103913*10^28,42853038103920*10^28,true⟩
def joinI := q 4000*logJ
def costJ := q 4000*((q 1000+q 535)*logJ-q 535)
def curv := (q 535-q 290)*(q 535-q 290)/
  (q 2000*(q 350/q 3000-q 60/q 4000-q 535+costJ))
def spliceI := q 1000+(q 535-q 290)/curv

def envRate (r : I) :=
  (q 104715/q 100000).cap
    (maxI (q 0) (((r/q 4000).cap ((r+logTwo)/q 5000)).exp-q 1000))

def headSlope (t : I) :=
  if t.le joinI then q 535 else envRate (maxI joinI t)

def gapI (t h : I) :=
  if t.le joinI then q 0 else
    let r := maxI joinI t
    let m := envRate r
    let f := (q 1000+m).log h
    let dual := (q 1000+m)*maxI (q 0) (f-logTwo)-maxI (q 0) (m-q 1000)
    let line := m*r-q 4000*((q 1000+m)*f-m)-dual
    line-(q 535*r-costJ)

def slopeI (t : I) :=
  let x := (q 1000).cap t
  let y := maxI (q 0) (spliceI.cap t-q 1000)
  x*x*(q 350-q 60*x)+curv*y+(headSlope t-q 535)

def priceI (t h : I) :=
  let x := (q 1000).cap t
  let y := maxI (q 0) (spliceI.cap t-q 1000)
  let z := maxI (q 0) (t-spliceI)
  let b₀ := q 350*(x*x*x)/q 3000-q 60*(x*x*x*x)/q 4000
  b₀ + q 290*y + curv*y*y/q 2000 + q 535*z + gapI t h

def shiftI (b : I) := logTwo.cap (q 1000/q 6000*(q 1000-b)/b)

def upperI (b h : I) :=
  let ξ := shiftI b
  let m := slopeI (-(b.log h)+ξ)
  let w := maxI (m-b) (q 0)
  (q 1000+ξ)*m+w*w/q 2000

def lowerI (b h k : I) :=
  let f := b.log h
  b-q 1000-f+priceI (-f+shiftI b) k

def test (b _ : I) (h : List I) : Bool :=
  b.pos && b.le (q 1000) &&
    (upperI b.low (hint h 0) + q 1/q 1000000).lt (lowerI b.high (hint h 1) (hint h 2))

end JointEntropy.Hex.ReserveMid
