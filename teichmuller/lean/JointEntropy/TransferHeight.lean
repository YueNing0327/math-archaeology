import JointEntropy.TransferDefs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Scale the auxiliary heights, not the grid. A change of variables in
the level integral contributes precisely one reciprocal factor. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {a : ℝ}

theorem onTop_scale (ha : 0 < a) (E : Set (Cell d m)) (v : Cell d m → ℝ) (t : ℝ) :
    onTop E (fun x => v x / a) t = onTop E v (a*t) := by
  ext x
  simp only [onTop, mem_ofPred_eq, lt_div_iff₀ ha, mul_comm t a]

theorem gridT2_scale (ha : 0 < a) (p : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) :
    gridT2 p E (fun y => v y / a) k x = gridT2 p E v k x / a := by
  have he : levelBill p E (fun y => v y / a) k x =
      fun t => levelBill p E v k x (a*t) := by
    funext t
    unfold levelBill
    rw [onTop_scale ha]
  rw [gridT2, he, integral_comp_mul_left_Ioi _ _ ha, mul_zero, smul_eq_mul,
    div_eq_inv_mul, gridT2]

theorem widthCharge_scale (ha : 0 < a) (p : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) :
    widthCharge p E (fun x => v x / a) k = widthCharge p E v k / a := by
  rw [widthCharge, widthCharge, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => gridT2_scale ha p E v k x

theorem blockVolume_scale (_ha : 0 < a) (E : Set (Cell d m)) (v : Cell d m → ℝ) :
    blockVolume E (fun x => v x/a) = blockVolume E v / a := by
  rw [blockVolume, blockVolume, weightSum_eq, weightSum_eq, Finset.sum_div]

variable {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

/-- The zero-length prefix always bounds the normalized displacement. -/
theorem secondHt_bounds (I : Cell d m → Set ℝ) (x : Cell d m) :
    secondHt I x ∈ Icc (0:ℝ) (rowLength I x / 2) := by
  obtain ⟨hl, hu⟩ := height_at_bounds (d := 0.173) (by norm_num) (I x)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hl, hu.trans_eq ?_⟩
  unfold rowLength
  field_simp

theorem bad_subset (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) : badBase I ⊆ D := by
  intro x hx
  have h := lt_of_lt_of_le (show 0 < secondHt I x from hx) (secondHt_bounds I x).2
  exact (hd x).mpr (by linarith only [h])

theorem blockVolume_second (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) :
    blockVolume D (secondHt I) = blockVolume (badBase I) (secondHt I) := by
  unfold blockVolume weightSum
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ badBase I
  · rw [indicator_of_mem (bad_subset hd h), indicator_of_mem h]
  · have hz : secondHt I x = 0 :=
      le_antisymm (not_lt.mp h) (secondHt_bounds I x).1
    simp [indicator_apply, hz]

theorem blockVolume_split (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) :
    blockVolume D (rowLength I) =
      blockVolume D (firstHt I) + blockVolume (badBase I) (secondHt I) := by
  rw [← blockVolume_second hd]
  simp only [blockVolume, weightSum_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (sub_add_cancel (rowLength I x) (secondHt I x)).symm

end JointEntropy.Grid

