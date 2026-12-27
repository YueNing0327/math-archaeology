import JointEntropy.MergeDefs
import JointEntropy.TransferHeight

/-! Unit costs for a merged row. Only a positive-height row may cost
two seats; zero-length rows are dealt with before cancelling any length. -/
namespace JointEntropy.Grid
open MeasureTheory Set
open scoped Classical

variable {d m : ℕ} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

theorem seats_nonneg (D : Set (Cell d m)) : 0 ≤ seats D := by
  rw [seats, weightSum_eq]
  exact Finset.sum_nonneg fun _ _ => zero_le_one

theorem recess_bound (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) :
    recess I ≤ seats D + seats (badBase I) := by
  simp only [recess, seats, weightSum, indicator_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ D
  · have hl : 0 < volume.real (I x) := (hd x).mp hx
    have he : volume.real (I x) / correctedLengthAt 0.173 (I x) =
        Real.exp (2 * Real.log 2 * secondHt I x / volume.real (I x)) := by
      rw [correctedLengthAt, neg_div, Real.exp_neg, secondHt]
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

theorem volume_seats (_hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hs : ∀ x, I x ⊆ Ioo 0 1) :
    blockVolume D (rowLength I) ≤ seats D := by
  rw [blockVolume, seats, weightSum_eq, weightSum_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  exact (measureReal_mono (μ := volume) (hs x) measure_Ioo_lt_top.ne).trans
    (by norm_num [Real.volume_real_Ioo])

theorem proj_seats [NeZero m] (D : Set (Cell d m)) (k : Fin d) :
    projMass D k ≤ seats D := by
  have he := sum_line_density D k (fun _ => (1:ℝ))
  rw [seats, weightSum, he, projMass]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (frac_mem _).2 (frac_mem _).1

end JointEntropy.Grid
