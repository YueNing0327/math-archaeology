import JointEntropy.NarrowDefs
import JointEntropy.NarrowHeightTrace

/-! Accounting on the narrow grid, with displacement 1/6. The first and
second heights sum to the actual row length, including on empty rows. -/
namespace JointEntropy.Grid.Narrow
open MeasureTheory Set
open scoped Classical

variable {d m : ℕ} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

/-- The zero-length prefix always bounds the normalized displacement. -/
theorem secondHt_bounds (I : Cell d m → Set ℝ) (x : Cell d m) :
    secondHt I x ∈ Icc (0:ℝ) (rowLength I x / 2) := by
  obtain ⟨hl, hu⟩ := height_at_bounds (d := 1/6) (by norm_num) (I x)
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

theorem recess_bound (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) :
    recess I ≤ seats D + seats (badBase I) := by
  simp only [recess, seats, weightSum, indicator_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ D
  · have hl : 0 < volume.real (I x) := (hd x).mp hx
    have he : volume.real (I x) / correctedLength (I x) =
        Real.exp (2 * Real.log 2 * secondHt I x / volume.real (I x)) := by
      rw [correctedLength, neg_div, Real.exp_neg, secondHt]
      field_simp
    rw [indicator_of_mem hx, he]
    by_cases hb : x ∈ badBase I
    · rw [indicator_of_mem hb, one_add_one_eq_two]
      refine le_trans ?_ (Real.exp_log (by norm_num : (0:ℝ) < 2)).le
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hl]
      have hu : secondHt I x ≤ volume.real (I x)/2 := (secondHt_bounds I x).2
      linarith only [mul_le_mul_of_nonneg_left hu (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    · have hh : secondHt I x = 0 := le_antisymm (not_lt.mp hb) (secondHt_bounds I x).1
      simp [hb, hh]
  · have hl : volume.real (I x) = 0 :=
      le_antisymm (not_lt.mp (mt (hd x).mpr hx)) measureReal_nonneg
    have hb : x ∉ badBase I := fun h => hx (bad_subset hd h)
    simp [hx, hb, hl]

end JointEntropy.Grid.Narrow
