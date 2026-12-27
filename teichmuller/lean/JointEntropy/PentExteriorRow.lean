import JointEntropy.PentExteriorTangent

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

/-- Only the portion strictly beyond the physical cutoff pays. -/
theorem window (hZ : 0 < Z) {S : Set ℝ} (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    (∫ y in S, rate Z y) ≤ min (1.33+1.28*(volume.real (S ∩ Ioi Z)/Z))
      (4+0.07*(volume.real (S ∩ Ioi Z)/Z)) := by
  have he : (∫ y in S, rate Z y) = ∫ y in S ∩ Ioi Z, rate Z y := by
    rw [← setIntegral_indicator measurableSet_Ioi]
    congr 1
    ext y
    by_cases hy : Z < y <;> simp [rate,hy]
  rw [he]
  have h {b : ℝ} (hb : 1 ≤ b) := tangent hZ hb (hm.inter measurableSet_Ioi)
    (measure_ne_top_of_subset inter_subset_left hf) (inter_subset_right (s := S) (t := Ioi Z))
  have hv : 0 ≤ volume.real (S ∩ Ioi Z)/Z := div_nonneg measureReal_nonneg hZ.le
  exact le_min ((h (b := 1.7) (by norm_num)).trans (add_le_add first_tangent.1
    (mul_le_mul_of_nonneg_right first_tangent.2 hv)))
    ((h (b := 14) (by norm_num)).trans (add_le_add last_tangent.1
      (mul_le_mul_of_nonneg_right last_tangent.2 hv)))

def quote (badRow : Bool) (s t : ℝ) :=
  if badRow then min (1.33+1.28*(s/t)) (4+0.07*(s/t))
  else if s ≤ t then 0 else 1.33+1.28*(s/t-1)

theorem row_window (hZ : 0 < Z) (hL : 0 < L) (hle : L ≤ Z) (A : Set (Fin m)) :
    (∫ y in strip A, rate Z y) ≤ quote (decide (bad A)) (frac A) L := by
  have hf : volume (strip A) ≠ ⊤ := measure_ne_top_of_subset (strip_sub A) measure_Ioo_lt_top.ne
  have h := window hZ (strip_measurable A) hf
  have hn : 0 ≤ frac A := (frac_mem A).1
  by_cases ha : bad A
  · have ht : volume.real (strip A ∩ Ioi Z)/Z ≤ frac A/L := by
      refine (div_le_div_of_nonneg_right (measureReal_mono inter_subset_left hf) hZ.le).trans ?_
      rw [strip_volume]; exact div_le_div_of_nonneg_left hn hL hle
    simp only [quote,ha,decide_true,ite_true]
    exact h.trans (min_le_min (by linarith only [ht]) (by linarith only [ht]))
  have he := strip_lower (good_lower ha)
  simp only [quote,ha,decide_false,Bool.false_eq_true,ite_false]
  split
  · rename_i hs
    rw [setIntegral_congr_set he]
    exact le_of_eq ((setIntegral_congr_fun measurableSet_Ioo (show EqOn (rate Z) (fun _ => 0)
      (Ioo 0 (frac A)) from fun y hy => ite_eq_right (not_lt.mpr (hy.2.le.trans (hs.trans hle))))).trans
      (by simp))
  · rename_i hs
    have eq : volume.real (strip A ∩ Ioi Z) = max (frac A-Z) 0 := by
      rw [measureReal_congr (he.inter (Filter.EventuallyEqSet.rfl : Ioi Z =ᵐ[volume] Ioi Z)),
        show Ioo 0 (frac A) ∩ Ioi Z = Ioo Z (frac A) by
          ext y; simp only [mem_inter_iff,mem_Ioo,mem_Ioi]; grind,Real.volume_real_Ioo]
    have ht : volume.real (strip A ∩ Ioi Z)/Z ≤ frac A/L-1 := by
      rw [eq,← max_div_div_right hZ.le]
      refine max_le ?_ ?_
      · rw [sub_div,div_self hZ.ne']
        exact sub_le_sub (div_le_div_of_nonneg_left hn hL hle) le_rfl
      · rw [zero_div]; exact sub_nonneg.mpr ((one_le_div hL).mpr (le_of_not_ge hs))
    exact (h.trans (min_le_left _ _)).trans (by linarith only [ht])

end JointEntropy.Grid.PentExterior
