import JointEntropy.SitePlane
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Count the two triangular shadows on the same cells. A cell off
the diagonal contributes its full area on one side and nothing on the
other. On the diagonal each side sees half its area. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp Quart
variable {m : ℕ}

private def tile (x y : Fin m) := ∫ u in segment x, width y u

private theorem tile_pair (x y : Fin m) : tile x y + tile y x = (1/(m:ℝ))^2 := by
  have ordered {i j : Fin m} (h : i < j) : tile i j + tile j i = (1/(m:ℝ))^2 := by
    have he : ((i.val:ℝ)+1)/m ≤ (j.val:ℝ)/m :=
      div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) (Nat.cast_nonneg m)
    have h₁ : EqOn (width j) (fun _ => 0) (segment i) := by
      intro t ht
      rw [width_formula]
      exact max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans (ht.2.le.trans he)))
    have h₂ : EqOn (width i) (fun _ => 1/(m:ℝ)) (segment j) := by
      intro t ht
      have hi : segment i ⊆ Ioo 0 t :=
        Ioo_subset_Ioo (by positivity) (he.trans ht.1.le)
      rw [width, span, inter_eq_self_of_subset_left hi, segment_length]
    rw [tile, tile, setIntegral_congr_fun (segment_measurable i) h₁,
      setIntegral_congr_fun (segment_measurable j) h₂, integral_zero, zero_add,
      setIntegral_const, segment_length, smul_eq_mul, sq]
  rcases lt_trichotomy x y with h|rfl|h
  · exact ordered h
  · have hc : EqOn (width x) (fun u => u - (x.val:ℝ)/m) (segment x) := by
      intro u hu
      rw [width_formula, min_eq_right hu.2.le, max_eq_left (sub_nonneg.mpr hu.1.le)]
    have hx : (x.val:ℝ)/m ≤ ((x.val:ℝ)+1)/m :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg m)
    rw [tile, setIntegral_congr_fun (segment_measurable x) hc, segment,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · rw [add_comm]
    exact ordered h

private theorem tiles (I : Rows m) :
    shadow I = ∑ x, ∑ y, if x ∈ I y then tile x y else 0 := by
  unfold shadow
  refine Finset.sum_congr rfl fun x _ => ?_
  have hi (y : Fin m) (_ : y ∈ Finset.univ) :
      IntegrableOn (fun u => (col I x).indicator (fun j => width j u) y) (segment x) := by
    by_cases h : y ∈ col I x
    · simp only [indicator_of_mem h]
      exact (width_continuous y).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simp only [indicator_of_notMem h]
    exact integrableOn_zero
  simp_rw [len_sum]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ I y
  · simp only [indicator_of_mem (show y ∈ col I x from h),ite_eq_left h,tile]
  simp only [indicator_of_notMem (show y ∉ col I x from h),ite_eq_right h,integral_zero]

private theorem count (S : Set (Fin m)) (c : ℝ) :
    (∑ x, if x ∈ S then c else 0) = (S.ncard:ℝ)*c := by
  simpa [ncard_eq_toFinset_card', indicator_apply] using
    Finset.sum_indicator_subset (fun _ => c) (Finset.subset_univ S.toFinset)

theorem shadow_sum [NeZero m] (I J : Rows m) (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    shadow I + shadow J = sheetArea I := by
  rw [tiles I, tiles J, Finset.sum_comm, ← Finset.sum_add_distrib, sheetArea, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ x, if x ∈ I y then (1/(m:ℝ))^2 else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h x y]
    split
    · exact tile_pair _ _
    · rw [zero_add]
  · rw [count, frac]; ring

theorem sheet_eq [NeZero m] (I J : Rows m) (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    sheetArea I = sheetArea J := by
  rw [← shadow_sum I J h, ← shadow_sum J I (fun x y => (h y x).symm), add_comm]

theorem sheet_le [NeZero m] (I J : Rows m) (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    sheetArea I ≤ frac (Quart.deck I)*frac (Quart.deck J) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs (y : Fin m) : I y ⊆ Quart.deck J := by
    intro x hx
    exact div_pos (Nat.cast_pos.mpr ((ncard_pos (J x).toFinite).mpr
      ⟨y,(h x y).mp hx⟩)) hm
  unfold sheetArea
  calc
    _ ≤ (∑ y, if y ∈ Quart.deck I then frac (Quart.deck J) else 0)/(m:ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) hm.le
      split
      · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard (hs y))) hm.le
      · rename_i hy
        exact not_lt.mp hy
    _ = _ := by rw [count, ← div_mul_eq_mul_div]; rfl

end JointEntropy.Grid.Site
end
