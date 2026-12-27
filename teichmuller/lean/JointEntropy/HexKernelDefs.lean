import JointEntropy.HexRoofDefs
import JointEntropy.IntervalExp
import JointEntropy.IntervalCover

/-! Height domination table of six-large.md. Q=0 denotes all scales;
the old kernel instead uses the cutoff-dependent multiplier. -/
noncomputable section
namespace JointEntropy.Hex
open Set

def Triple (old : Bool) (Q C d : ℝ) : Prop :=
    (old = false ∧ Q = 0 ∧ C = 0.623 ∧ d = 0.69) ∨
    (old = false ∧ Q = 2 ∧ C = 0.509 ∧ d = 0.55) ∨
    (old = false ∧ Q = 2.5 ∧ C = 0.535 ∧ d = 0.57) ∨
    (old = false ∧ Q = 3 ∧ C = 0.554 ∧ d = 0.58) ∨
    (old = false ∧ Q = 3.5 ∧ C = 0.57 ∧ d = 0.58) ∨
    (old = false ∧ Q = 4 ∧ C = 0.58 ∧ d = 0.59) ∨
    (old = false ∧ Q = 5 ∧ C = 0.595 ∧ d = 0.61) ∨
    (old = true ∧ Q = 0 ∧ C = 0.974 ∧ d = 0.4)

def effective (old : Bool) (p y u : ℝ) :=
  if old then kernel p u
  else (1-u)*(Grid.disc p (y*(1-u)^p)-Grid.disc p y)

def kCap (Q : ℝ) := if Q = 0 then 1 else Q/(1+Q)

end JointEntropy.Hex
end
namespace JointEntropy.Hex.Check
open JointEntropy.Cert

def exponents : I := ⟨7916330*10^36,7916331*10^36,true⟩

def kernelTest (old : Bool) (Q C d u p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one-one/p
  let r := one-u
  let H := (-u)*u.log (hint h 0)
  let J := u*r
  let X := r.pow p (hint h 1)
  let cost := if old then g*r*(one-X)
    else if Q.pos && ((one+Q)*r.pow (p/(one+g)) (hint h 1)).le (one+Q*X) then
      r*((one+Q*X).pow (-g) (hint h 2)-(one+Q).pow (-g) (hint h 3))
    else
      let t := one-r.pow ((p-one)/(one+g)) (hint h 1)
      r*(t*(t/(one-X)).pow g (hint h 2))
  cost.le (q 2000*(C*H)) &&
    cost.le (q 2000*((C-d*q 300)*H+q 300*J))

end JointEntropy.Hex.Check
