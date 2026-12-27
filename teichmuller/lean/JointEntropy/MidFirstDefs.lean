import JointEntropy.FeeDefs

/-! The prefix price d is shared between both axes. At d = 1/6
these definitions reduce to the original seven-dimensional ones. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy

def firstHeightAt (d : ℝ) (A : Set ℝ) := volume.real A - height d A

def firstRowsAt {Y : Type*} (d : ℝ) (I : Y → Set ℝ) (y : Y) : Set ℝ :=
  Ioo 0 (firstHeightAt d (I y))

def feeAt (d : ℝ) (A : Set ℝ) : ℝ := 2 * Real.log 2 * height d A

def pairFeeAt (d : ℝ) (A B : Set ℝ) : ℝ :=
  Real.log 2 * volume.real (A \ B) + d * volume.real (B \ A)

variable {d : ℝ}

theorem height_at_bounds (hd : d ∈ Icc (1/6:ℝ) 0.173) (A : Set ℝ) :
    0 ≤ height d A ∧ height d A ≤ Real.log 2 * volume.real A / (2 * Real.log 2) := by
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd.1
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cost (s : Ici (0:ℝ)) := pairFeeAt d A (Ioo 0 s.val)
  have hn (s : Ici (0:ℝ)) : 0 ≤ cost s :=
    add_nonneg (mul_nonneg hc.le measureReal_nonneg) (mul_nonneg hd0 measureReal_nonneg)
  have hlo : BddBelow (range cost) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hn s⟩
  refine ⟨div_nonneg (le_ciInf hn) (by positivity), div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact (ciInf_le hlo ⟨0, mem_Ici.mpr le_rfl⟩).trans_eq (by simp [cost, pairFeeAt])

end JointEntropy
