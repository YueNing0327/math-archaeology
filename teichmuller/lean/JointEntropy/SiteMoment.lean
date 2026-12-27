import JointEntropy.SiteDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Position-sensitive first moments. The primitive uses the original
strip, not an interval with the same width. Only the upper bound on the
moment is obtained by moving the strip to the right. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Classical
namespace JointEntropy.Grid.Site
open Ramp

variable {m : ℕ} {t : ℝ} {i : Fin m}

private def density (A : Set (Fin m)) := (strip A).indicator (fun y => y)

private theorem density_integrable (A : Set (Fin m)) : Integrable (density A) := by
  have h : IntegrableOn (fun y : ℝ => y) (Icc 0 1) := continuous_id'.integrableOn_Icc
  exact (h.mono_set ((strip_sub A).trans Ioo_subset_Icc_self)).integrable_indicator
    (strip_measurable A)

private theorem primitive (A : Set (Fin m)) (t : ℝ) :
    (∫ y in cut A t, y) = ∫ y in (0:ℝ)..t, density A y := by
  unfold density cut
  rcases le_total 0 t with ht|ht
  · rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator (strip_measurable A), inter_comm]
  · have he : Ioo t 0 ∩ strip A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      exact hy.1.2.not_ge (strip_sub A hy.2).1.le
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, setIntegral_indicator (strip_measurable A), he,
      Ioo_eq_empty_of_le ht, inter_empty, setIntegral_empty, neg_zero]

theorem B_cont (A : Set (Fin m)) : Continuous (B A) := by
  have hi := density_integrable A
  have hc := intervalIntegral.continuous_primitive
    (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0
  rw [show B A = fun t => (∫ y in (0:ℝ)..t, density A y) + (len A t)^2/2 by
    funext t; rw [B, primitive]]
  exact hc.add (((len_continuous A).pow 2).div_const 2)

private theorem density_on (A : Set (Fin m)) (h : t ∈ segment i) :
    density A t = if i ∈ A then t else 0 := by
  have he : t ∈ strip A ↔ i ∈ A := by
    constructor
    · intro ht
      obtain ⟨j,hj,hjt⟩ := mem_strip.mp ht
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (segment_disjoint hne) hjt h
      exact hji ▸ hj
    exact fun hi => mem_strip.mpr ⟨i,hi,h⟩
  simp only [density,indicator_apply,he]

theorem B_deriv (A : Set (Fin m)) (h : t ∈ segment i) :
    HasDerivAt (B A) (if i ∈ A then t+len A t else 0) t := by
  have he : density A =ᶠ[𝓝 t] (fun s => if i ∈ A then s else 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
    exact density_on A (show s ∈ segment i from hs)
  have hc : ContinuousAt (density A) t := by
    refine ContinuousAt.congr_of_eventuallyEq ?_ he
    by_cases hi : i ∈ A <;> simp [hi,continuousAt_const,continuousAt_id']
  have hi := density_integrable A
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hi.intervalIntegrable (a := 0)) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  rw [density_on A h] at hd
  convert hd.add (((len_deriv h A).pow 2).div_const 2) using 1
  · funext s
    simp only [B, primitive, Pi.add_apply, Pi.pow_apply]
  · split <;> norm_num

theorem B_jet (A : Set (Fin m)) (h : t ∈ segment i) :
    Jet (B A) t (if i ∈ A then 2*t else 0) := by
  refine (jet_of_deriv (B_deriv A h)).mono ?_
  split
  · linarith only [(len_bounds A (segment_sub i h).1.le).2]
  · exact le_rfl

theorem B_nonneg (A : Set (Fin m)) (ht : 0 ≤ t) : 0 ≤ B A t :=
  add_nonneg (setIntegral_nonneg (cut_measurable A t) fun _ hy => hy.2.1.le)
    (div_nonneg (pow_nonneg (len_bounds A ht).1 _) (by norm_num))

theorem B_le (A : Set (Fin m)) (ht : 0 ≤ t) : B A t ≤ t*len A t := by
  let r := t-len A t
  let S := cut A t
  let R := Ioo r t
  have hr : r ≤ t := sub_le_self _ (len_bounds A ht).1
  have hS : MeasurableSet S := cut_measurable A t
  have hR : MeasurableSet R := measurableSet_Ioo
  have hsub : S ⊆ Ioo 0 t := inter_subset_right
  have hs : IntegrableOn (fun y : ℝ => y) S :=
    continuous_id'.integrableOn_Icc.mono_set (hsub.trans Ioo_subset_Icc_self)
  have hs' : IntegrableOn (fun _ => r) S :=
    integrableOn_const (measure_ne_top_of_subset hsub measure_Ioo_lt_top.ne)
  have hu : IntegrableOn (fun y : ℝ => y) R :=
    continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hu' : IntegrableOn (fun _ => r) R := integrableOn_const measure_Ioo_lt_top.ne
  -- Centering the integrand at r turns both missing pieces into gains.
  have he : (∫ y in S, y-r) ≤ ∫ y in R, y-r := by
    rw [← integral_indicator hS, ← integral_indicator hR]
    refine integral_mono ((hs.sub hs').integrable_indicator hS)
      ((hu.sub hu').integrable_indicator hR) ?_
    intro y
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]
      by_cases h' : y ∈ R
      · rw [indicator_of_mem h']
      rw [indicator_of_notMem h']
      exact sub_nonpos.mpr (le_of_not_gt fun h₀ => h' ⟨h₀,(hsub h).2⟩)
    rw [indicator_of_notMem h]
    by_cases h' : y ∈ R
    · rw [indicator_of_mem h']
      exact sub_nonneg.mpr h'.1.le
    rw [indicator_of_notMem h']
  have hm : volume.real R = len A t := by
    rw [Real.volume_real_Ioo_of_le hr]
    exact sub_sub_cancel _ _
  have hi : (∫ y in R, y) = (t^2-r^2)/2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, integral_id]
  rw [integral_sub hs hs', integral_sub hu hu', setIntegral_const, setIntegral_const, hm, hi,
    show volume.real S = len A t from rfl] at he
  unfold S r at he
  unfold B
  linarith only [he]

end JointEntropy.Grid.Site
end
