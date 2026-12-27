import JointEntropy.GridStrip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A lower strip fills the prefix up to a null set. No division by
the length of an empty prefix is needed. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {m : ℕ}

theorem strip_lower {A : Set (Fin m)} (hA : IsLowerSet A) :
    strip A =ᵐ[volume] Ioo 0 (frac A) := by
  have hsub : strip A ⊆ Ioo 0 (frac A) := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_strip.mp hx
    have hinc : Finset.Iic i ⊆ A.toFinite.toFinset := by
      intro j hj
      simpa only [Set.Finite.mem_toFinset] using hA (Finset.mem_Iic.mp hj) hi
    have hcard : i.val + 1 ≤ A.ncard := by
      rw [← Fin.card_Iic, Set.ncard_eq_toFinset_card A]
      exact Finset.card_le_card hinc
    have hnum : (i.val:ℝ) + 1 ≤ A.ncard := by exact_mod_cast hcard
    exact ⟨(strip_sub A hx).1, hi'.2.trans_le (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg m))⟩
  refine ae_eq_of_subset_of_measure_ge hsub ?_
    (strip_measurable A).nullMeasurableSet measure_Ioo_lt_top.ne
  have hs := measure_ne_top_of_subset hsub (measure_Ioo_lt_top (μ := volume)).ne
  apply le_of_eq
  apply (measureReal_eq_measureReal_iff measure_Ioo_lt_top.ne hs).mp
  rw [strip_volume, Real.volume_real_Ioo, sub_zero, max_eq_left (frac_mem A).1]

theorem segment_avg (i : Fin m) (f : ℝ → ℝ) :
    (∫ t in Ioo (0:ℝ) 1, f (((i.val:ℝ)+t)/m)) = (m:ℝ) * ∫ t in segment i, f t := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hle : (i.val:ℝ) / m ≤ ((i.val:ℝ)+1)/m :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun x => f (x/m)) i.val,
    intervalIntegral.integral_comp_div f hm.ne', add_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  rfl

theorem strip_avg (A : Set (Fin m)) {f : ℝ → ℝ} (hf : Continuous f) :
    (m:ℝ) * (∫ t in strip A, f t) =
      ∑ i ∈ A.toFinset, ∫ t in Ioo (0:ℝ) 1, f (((i.val:ℝ)+t)/m) := by
  have he : strip A = ⋃ i ∈ A.toFinset, segment i := by simp [strip]
  have hdisj : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint segment :=
    fun _ _ _ _ h => segment_disjoint h
  have hi (i : Fin m) : IntegrableOn f (segment i) volume :=
    hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [he, integral_biUnion_finset _ (fun i _ => segment_measurable i)
    hdisj (fun i _ => hi i), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (segment_avg i f).symm)

theorem prefix_avg [NeZero m] {A : Set (Fin m)} (hA : IsLowerSet A)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (A.ncard:ℝ) * (∫ t in Ioo (0:ℝ) 1, f (t * frac A)) =
      ∑ i ∈ A.toFinset, ∫ t in Ioo (0:ℝ) 1, f (((i.val:ℝ)+t)/m) := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : (A.ncard:ℝ) = (m:ℝ)*frac A := (mul_div_cancel₀ _ hm).symm
  rw [← strip_avg A hf, setIntegral_congr_set (strip_lower hA), he,
    mul_assoc, ← smul_eq_mul (frac A), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.smul_integral_comp_mul_right,
    zero_mul, one_mul, intervalIntegral.integral_of_le (frac_mem A).1,
    integral_Ioc_eq_integral_Ioo]

theorem grid_avg (m : ℕ) [NeZero m] {f : ℝ → ℝ} (hf : Continuous f) :
    (m:ℝ) * (∫ t in Ioo (0:ℝ) 1, f t) =
      ∑ i : Fin m, ∫ t in Ioo (0:ℝ) 1, f (((i.val:ℝ)+t)/m) := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simpa [frac, Nat.card_eq_fintype_card, hm] using
    prefix_avg (A := (univ : Set (Fin m))) isLowerSet_univ hf

end JointEntropy.Grid

