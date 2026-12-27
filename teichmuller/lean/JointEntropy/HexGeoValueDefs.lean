import JointEntropy.HexGeoDefs
import JointEntropy.HexReserveMidEval
import JointEntropy.HexCheckDefs
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Hex.ReserveMid (maxI priceI)
open JointEntropy.Hex.Check (face)
def logF : I := face.log ⟨71647300586340*10^28,71647300586349*10^28,true⟩
def M₀ : I := face-q 1000
def plus (x : I) : I :=
  let t := logF.cap (maxI (q 0) x)
  t.exp-q 1000-t+M₀*maxI (q 0) (x-logF)
def al (i : ℤ) : I := if i = 0 then q 0 else if i = 1 then M₀ else M₀-q 67
def kd (i : ℤ) : I := if i = 0 then q 0 else if i = 1 then q 520 else q 380
def value (pos : Bool) (n R m u y t : I) (i : ℤ) (h : List I) : I :=
  let one := q 1000
  let d := q 157
  let r := (-y).exp
  let V := one+r*(d+u)
  let T := y+(one+d+u)-V
  let D := (one+d+u)*M₀-y-r*V*(al i-kd i*T)
  let tax := if R.le (q 0) then q 0 else R*(u.log (hint h 0)+u)
  let base := (one+d+u)*M₀+u+n*D-tax
  if pos then
    let C := (one+m)*(one+m).log (hint h 1)-m
    let J := m*T+(one-m/M₀)*plus T
    base-(one-R+m)*(u+y)-C-n*J
  else
    let B := priceI t (hint h 1)
    let P := plus (T-t) - priceI (maxI (q 0) (-(T-t))) (hint h 2)
    base+(R-one)*t-(one+n)*B-n*P
end JointEntropy.Hex.Eval.Check
