import JointEntropy.HexRampDefs
import JointEntropy.HexNormal

/-! Convert the normal test on the shrunken coordinates into the rate
of physical projection charges. All lengths use displacement 0.157. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand
  Claim speed planeRate sliced drate penalty scaled_dues scaled_normal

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

theorem scaled_dues [NeZero m] (D : Set (Cell d m)) (ht : 0 < t) (k : Fin d) :
    t^d * (∫ x in shrinkRegion D t, Six.unitCost (fiber (shrinkRegion D t) k x)) =
      dues D k t :=
  scaled_section D ht k _ (Six.invoice_eq (shrink_region_meas D t) (shrink_sub D ht) k).1

theorem scaled_normal [NeZero m] (hn : Six.NormalTest p c)
    (hp : 1 < p) (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    gMean p c * totalArea D t - JointEntropy.Grid.Ramp.normal p c D t ≤
      ∑ k, qHat p c k * dues D k t := by
  have hsub := shrink_sub D ht
  have h := hn (shrinkRegion D t) (shrink_region_meas D t) hsub
  have hi := (unit_integrable (disc_power_continuous hp hc)).mono_set hsub
  have hg := (unit_integrable (continuous_const (y := gMean p c))).mono_set hsub
  rw [integral_sub hg hi, setIntegral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_pos ht d).le
  rw [mul_sub, ← mul_assoc, scaled_area D ht, mul_comm _ (gMean p c),
    scaled_integral D ht hi, Finset.mul_sum] at h'
  simp_rw [mul_left_comm (t^d) (qHat p c _), scaled_dues D ht] at h'
  exact h'

/-- The six-dimensional normal test is unconditional on the entire
prescribed exponent range, including the right endpoint. -/
theorem scaled_normal_of_range [NeZero m] (hp : p ∈ Ioc (1:ℝ) (Teichmuller.R 6))
    (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    gMean p c * totalArea D t - JointEntropy.Grid.Ramp.normal p c D t ≤
      ∑ k, qHat p c k * dues D k t :=
  scaled_normal (Six.normal_of_range hp hc) hp.1 hc D ht

end JointEntropy.Grid.Six.Ramp
