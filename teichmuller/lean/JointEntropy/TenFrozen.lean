import JointEntropy.MidFrozen
import JointEntropy.TenPrice

/-! Freeze the original vertical cost before replacing the physical
sections by initial intervals. The horizontal lengths are recomputed. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten

def frozenTerm (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) :=
  price r (midVerticalCost (I z.1) - midCrossCost U (bottomRows I) z)

def frozenPrice (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, frozenTerm r U I z ∂sheet U (bottomRows I)

def removedCost (A : Set ℝ) : ℝ :=
  1 + midVerticalCost A + positivePrice 1.431 (midVerticalCost A)

def deleteBill (A : Set ℝ) :=
  let l := volume.real A
  let v := height 0.173 A
  v * removedCost A + (l-v)*(1.431 * prefixGap l v)

end JointEntropy.Ten
