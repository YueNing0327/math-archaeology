import JointEntropy.GridNormalDefs
import JointEntropy.GridUpperCharge

/-! The equal-grid version of the arbitrary-dimensional projection
kernel. Permutations are ranks; no distribution of exponential races is
assumed. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ}

abbrev Rank (d m : ℕ) := Fin d → Equiv.Perm (Fin m)

def first (σ : Equiv.Perm (Fin m)) (A : Set (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ A ∧ ∀ j ∈ A, σ i ≤ σ j then 1 else 0

def win (Q : Fin d → Set (Fin m)) (σ : Rank d m) (x : Cell d m) :=
  ∏ j, first (σ j) (Q j) (x j)

def enlarged (E : Set (Cell d m)) (Q : Fin d → Set (Fin m)) (x : Cell d m) :=
  fun j => line E j x ∪ Q j

def front (A : Set (Fin m)) : Set (Fin m) := {i | i.val < A.ncard}

def firstMean (A : Set (Fin m)) (w : Fin m → ℝ) :=
  ((A.ncard:ℝ))⁻¹ * ∑ i, (front A).indicator w i

def lineBox (E : Set (Cell d m)) (x : Cell d m) : Set (Cell d m) :=
  univ.pi (fun j => front (line E j x))

def boxMean (E : Set (Cell d m)) (f : Cell d m → ℝ) (x : Cell d m) :=
  (∏ j, ((line E j x).ncard:ℝ))⁻¹ * weightSum f (lineBox E x)

def monoTensor (w : Fin d → Fin m → ℝ) (x : Cell d m) := ∏ j, w j (x j)

def BoxComparison (E : Set (Cell d m)) (f : Cell d m → ℝ) : Prop :=
  weightSum f E ≤ weightSum (boxMean E f) E

end JointEntropy.Grid

