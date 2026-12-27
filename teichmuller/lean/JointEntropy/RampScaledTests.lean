import JointEntropy.RampScale
import JointEntropy.RampMass
import JointEntropy.RampPure
import JointEntropy.RampScaledLines

/-! Apply both tests on the same normalized patch. The occupied base
contributes t^d. For the pure projection only, both the price and the
fiber length contribute another factor of t. No clipped width is cancelled. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {p r t : ℝ} {c : Pt d}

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

theorem scaled_area (D : Set (Cell d m)) (ht : 0 < t) :
    t^d * volume.real (shrinkRegion D t) = totalArea D t := by
  have hg := (unit_integrable (continuous_const (y := (1:ℝ)))).mono_set (shrink_sub D ht)
  simpa only [setIntegral_const, smul_eq_mul, mul_one, mass_eq, totalArea] using
    scaled_integral D ht hg

private theorem scaled_section [NeZero m] (D : Set (Cell d m)) (ht : 0 < t)
    (k : Fin d) (F : Set ℝ → ℝ)
    (hg : IntegrableOn (fun x => F (fiber (shrinkRegion D t) k x)) (shrinkRegion D t)) :
    t^d * (∫ x in shrinkRegion D t, F (fiber (shrinkRegion D t) k x)) =
      axes k t (fun x => len (line D k x) t * F (dilation t⁻¹ (cut (line D k x) t))) := by
  rw [boxes_integral D ht hg, axes_weighted D k t (fun S => F (dilation t⁻¹ (cut S t))),
    weightSum_eq, Set.Finite.toFinset_eq_toFinset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : EqOn (fun y => F (fiber (shrinkRegion D t) k y))
      (fun _ => F (dilation t⁻¹ (cut (line D k x) t))) (shrinkBox x t) :=
    fun _ hy => congrArg F (shrink_fiber D ht k hy)
  have hmass := shrink_integral ht x (fun _ => (1:ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, mass_eq] at hmass
  rw [setIntegral_congr_fun (shrink_box_meas x t) he, setIntegral_const, smul_eq_mul,
    ← mul_assoc, ← hmass]

private theorem physical_root (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (y : Pt d) :
    t * rootCost p c 1 (fun j => y j/t) = rootCost p c t y := by
  have he : powerSum p c (fun j => y j/t) = powerSum p (zoom p c t) y := by
    unfold powerSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le, zoom]
    ring
  rw [rootCost, he, ← rootCost, rootCost_scale hp hc ht zero_le_one, mul_one]

theorem scaled_pay (hp : 1 < p) (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    t * (t^d * ∫ u in shrinkRegion D t, rootCost p c 1 u) = pay p c D (fun _ => t) t := by
  have hi := (unit_integrable (rootCost_continuous hp c 1)).mono_set (shrink_sub D ht)
  rw [mul_left_comm, ← integral_const_mul]
  have h := scaled_integral D ht (hi.const_mul t)
  simp only [physical_root hp hc ht] at h
  simpa only [pay, min_self] using h

theorem scaled_projection [NeZero m] (D : Set (Cell d m)) (ht : 0 < t) (k : Fin d) :
    t * (t^d * ∫ x in shrinkRegion D t, volume.real (fiber (shrinkRegion D t) k x)) =
      projection D k t := by
  have hi := fiber_integrable (shrink_region_meas D t) (shrink_sub D ht) k
  rw [scaled_section D ht k (fun S => volume.real S) hi, projection, axes, axes,
    mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dilate_volume (inv_pos.mpr ht)]
  unfold len
  field_simp

theorem scaled_dues [NeZero m] (hr : 9 ≤ r) (D : Set (Cell d m)) (ht : 0 < t) (k : Fin d) :
    t^d * (∫ x in shrinkRegion D t, unitCost (midB r) (fiber (shrinkRegion D t) k x)) =
      dues r D k t :=
  scaled_section D ht k _ (invoice_eq hr (shrink_region_meas D t) (shrink_sub D ht) k).1

theorem scaled_pure [NeZero m] (hp : 1 < p) (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    gMean p c * (t * totalArea D t) + (∑ k, qMean p c k * projection D k t) ≤
      pay p c D (fun _ => t) t := by
  have h := pure_measurable hp hc (shrink_region_meas D t) (shrink_sub D ht)
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_pos ht d).le) ht.le
  rw [scaled_pay hp hc D ht, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    mul_left_comm (t^d) (gMean p c), mul_left_comm t (gMean p c), scaled_area D ht] at h'
  simp_rw [mul_left_comm (t^d) (qMean p c _), mul_left_comm t (qMean p c _),
    scaled_projection D ht] at h'
  exact h'

theorem scaled_normal [NeZero m] (hn : NormalTest p c (midB r)) (hr : 9 ≤ r)
    (hp : 1 < p) (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    gMean p c * totalArea D t - normal p c D t ≤
      ∑ k, qHat p c k * dues r D k t := by
  have hsub := shrink_sub D ht
  have h := hn (shrinkRegion D t) (shrink_region_meas D t) hsub
  have hi := (unit_integrable (disc_power_continuous hp hc)).mono_set hsub
  have hg := (unit_integrable (continuous_const (y := gMean p c))).mono_set hsub
  rw [integral_sub hg hi, setIntegral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_pos ht d).le
  rw [mul_sub, ← mul_assoc, scaled_area D ht, mul_comm _ (gMean p c),
    scaled_integral D ht hi, Finset.mul_sum] at h'
  simp_rw [mul_left_comm (t^d) (qHat p c _), scaled_dues hr D ht] at h'
  exact h'

end JointEntropy.Grid.Ramp
end
