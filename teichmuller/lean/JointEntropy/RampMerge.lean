import JointEntropy.RampPayDefs
import JointEntropy.RampDefs

/-! On a new wall at height t, the merged bill is tested once at the
clipped graph and once at constant height t. Both tests retain the same
active base, including when the clipping occurs inside a grid cell. -/
namespace JointEntropy.Grid.Ramp
open MeasureTheory Set

variable {d m : ℕ} {p t : ℝ} {c : Pt (d+1)}

private theorem wall_cell (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1))
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Cell d m) :
    boost p c k * ((1 - tilt c k) * (∫ y in productBox x t, rootCost p (merged c k) s y)
      + tilt c k * (∫ y in productBox x t, rootCost p (merged c k) t y)) ≤
    ∫ y in productBox x t, rootCost p c s (k.insertNth t y) := by
  have hsub : productBox x t ⊆ unit d :=
    fun _ hy i hi => segment_sub (x i) (hy i hi).1
  have hleft := (unit_integrable (rootCost_continuous hp (merged c k) s)).mono_set hsub
  have hright := (unit_integrable (rootCost_continuous hp (merged c k) t)).mono_set hsub
  have hcont : Continuous (fun y : Pt d => (k.insertNth t y : Pt (d+1))) := by
    apply continuous_pi
    rw [Fin.forall_iff_succAbove k]
    constructor
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · intro j
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply j
  have hwall := (unit_integrable ((rootCost_continuous hp c s).comp hcont)).mono_set hsub
  have h₁ := hleft.integrable.const_mul (1 - tilt c k)
  have h₂ := hright.integrable.const_mul (tilt c k)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂, ← integral_const_mul]
  exact integral_mono ((h₁.add h₂).const_mul _) hwall
    (fun y => merged_root_mix hp.le hc k hs ht y)

theorem wall_mix (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1)) {f : Cell d m → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    let θ := tilt c k
    let b := merged c k
    boost p c k * ((1-θ)*pay p b (active f 0) f t +
      θ*pay p b (active f 0) (fun _ => t) t) ≤ onWall p c k f t := by
  simp only [pay, onWall, weightSum_eq, min_self, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => wall_cell hp hc k (le_min (hf x) ht.le) ht.le x

theorem bulk_bound {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    bulk f t ≤ t * totalArea (active f 0) t := by
  rw [bulk, totalArea, weightSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hf x).eq_or_lt with h | h
  · have hx : x ∉ active f 0 := not_lt.mpr h.ge
    rw [indicator_of_notMem hx, ← h, min_eq_left ht.le, mul_zero, mul_zero]
  · have hm : 0 ≤ mass x t := Finset.prod_nonneg fun _ _ => measureReal_nonneg
    rw [indicator_of_mem (show x ∈ active f 0 from h), mul_comm t]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm

end JointEntropy.Grid.Ramp
