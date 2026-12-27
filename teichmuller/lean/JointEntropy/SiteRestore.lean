import JointEntropy.SiteNormal
import JointEntropy.SiteScaleLine
import JointEntropy.SiteScale

/-! Scaling in the normal and constant-height comparisons. -/
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp JointEntropy.Cross
variable {d m : ℕ} {p t : ℝ} {c : Pt d}

private theorem boxes_integral (D : Set (Cell d m)) (ht : 0 < t) {g : Pt d → ℝ}
    (hg : IntegrableOn g (shrinkRegion D t)) :
    (∫ y in shrinkRegion D t, g y) =
      ∑ x ∈ D.toFinset, ∫ y in shrinkBox x t, g y := by
  have he : shrinkRegion D t = ⋃ x ∈ D.toFinset, shrinkBox x t := by simp [shrinkRegion]
  rw [he]
  refine integral_biUnion_finset _ (fun x _ => shrink_box_meas x t)
    (fun _ _ _ _ h => shrink_disjoint ht h) fun x hx => hg.mono_set ?_
  exact fun _ hu => mem_shrinkRegion.mpr ⟨x, Set.mem_toFinset.mp hx, hu⟩

private theorem scaled_integral (D : Set (Cell d m)) (ht : 0 < t) {g : Pt d → ℝ}
    (hg : IntegrableOn g (shrinkRegion D t)) :
    t^d * (∫ y in shrinkRegion D t, g y) =
      weightSum (fun x => ∫ y in productBox x t, g (fun j => y j/t)) D := by
  rw [boxes_integral D ht hg, weightSum_eq, Set.Finite.toFinset_eq_toFinset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (shrink_integral ht x g).symm


theorem normal_face [NeZero m] (hp : 1<p) (hc : 0≤c)
    (D : Set (Cell d m)) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * totalArea D t - normal p c D t ≤
      ∑ k, qHat p c k * axes k t (fun x => scaled p (line D k x) t) := by
  have hsub := shrink_sub D ht.1
  have h := normal_integral hp hc (shrink_region_meas D t) hsub
  have hi := (unit_integrable (disc_power_continuous hp hc)).mono_set hsub
  have hg := (unit_integrable (continuous_const (y := gMean p c))).mono_set hsub
  rw [integral_sub hg hi, setIntegral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_pos ht.1 d).le
  rw [mul_sub, ← mul_assoc, scaled_area D ht.1, mul_comm _ (gMean p c),
    scaled_integral D ht.1 hi, Finset.mul_sum] at h'
  simp_rw [mul_left_comm (t^d) (qHat p c _),account,scale_line D _ (angle p) ht] at h'
  simp_rw [scaled_cut p _ ht.1]
  exact h'

theorem flat_t [NeZero m] (hp : 1<p) (hc : 0≤c) (D : Set (Cell d m))
    (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (t*totalArea D t) + ∑ j, qMean p c j * proj D j t ≤
      money D (rootCost p c t) t := by
  let b := zoom p c t
  have hb : 0 ≤ b := fun j => div_nonneg (hc j) (Real.rpow_nonneg ht.1.le _)
  have he : coeffs p b t = c := by
    funext j
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht.1 p).ne'
  have hi := mul_le_mul_of_nonneg_left (clipped hp b hb D t ⟨ht.1.le,ht.2⟩) ht.1.le
  rw [debit,base,he,mul_add,Finset.mul_sum,mul_left_comm t (gMean p c),
    ← money_mul] at hi
  unfold b at hi he
  simp_rw [← mul_assoc t (unitRate p (zoom p c t) _ t),unitRate_eq hp (zoom p c t) _ ht.1.le,he,
    rootCost_scale hp hc ht.1 zero_le_one,mul_one] at hi
  exact hi

end JointEntropy.Grid.Site
