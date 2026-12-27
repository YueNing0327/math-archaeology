import JointEntropy.CrossScalar

/-! The angular kernel in a slice scaled by its first coordinate.
The set I may extend arbitrarily far above 1. A cutoff at 1 is used
only for the angular charge, never for the full line length. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Cross

def holes (I : Set ℝ) (y : ℝ) := volume.real (Ioo 0 y \ I)
def tailLen (I : Set ℝ) (w : ℝ) := volume.real (I ∩ Ioo w 1)
def angle (p : ℝ) (I : Set ℝ) := ∫ w in Ioo (0:ℝ) 1 \ I, ω p (tailLen I w)
def rescue (b : ℝ) (I : Set ℝ) (z c : ℝ) :=
  ∫ w in Ioo z c \ I, γ-gap b w
def rebate (b z : ℝ) := 0.85*b-0.70*min z b

def allowance (b s e : ℝ) (I : Set ℝ) (y : ℝ) :=
  if s ≤ 1 then G b s + rate b * holes I (min y 1)
  else if 1 < y then b/s+2*Real.sqrt ((1+e)/b)-3 else 0

def portion (b : ℝ) (I : Set ℝ) (z c : ℝ) :=
  let s := volume.real I
  let e := volume.real (I ∩ Ioi 1)
  (if s ≤ 1 then volume.real (I ∩ Ioo z c)*Q s else 0) +
    ∫ y in I ∩ Ioi c, allowance b s e I y

structure Track (I : Set ℝ) : Prop where
  meas : MeasurableSet I
  sub : I ⊆ Ioi 0
  finite : volume I ≠ ⊤
  pos : 0 < volume.real I

end JointEntropy.Cross
