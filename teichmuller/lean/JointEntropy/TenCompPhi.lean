import JointEntropy.TenCompDefs
import JointEntropy.TenStair
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compensation in dimension ten. The FTC is applied to the continuous
required curvature, not to the step function. The latter is only used for
upper bounds on three nonnegative weighted integrals. -/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp

variable {u : ℝ}

/-- At the apparent singularity the numerator is negative on a neighborhood,
so the truncated expression vanishes identically there. -/
theorem required_continuous : Continuous midRequired := by
  let f (x : ℝ) := 0.1020864*(1+(0.173+x))^2 + (1+2*(0.173+x))*0.431 - 1
  have hf : Continuous f := by unfold f; fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  change ContinuousAt (fun y : ℝ => max 0 (f y / (0.173+y)^2)) x
  by_cases h : 0.173+x = 0
  · have hn : f x < 0 := by unfold f; rw [h]; norm_num
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (mem_Iio.mp hy).le (sq_nonneg _))
  · exact continuousAt_const.max (hf.continuousAt.div
      ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero _ h))

private theorem slope_deriv_all (u : ℝ) : HasDerivAt slope (midRequired u) u := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (required_continuous.intervalIntegrable 0 u)
    required_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    required_continuous.continuousAt
  exact h.const_add (0.10 - midMass)

theorem slope_deriv (_hu : u ∈ Icc (0:ℝ) (Real.log 2)) :
    HasDerivAt slope (midRequired u) u := slope_deriv_all u

theorem slope_continuous : Continuous slope :=
  continuous_iff_continuousAt.mpr fun x => (slope_deriv_all x).continuousAt

private theorem phi_deriv_all (u : ℝ) : HasDerivAt phi (slope u) u :=
  intervalIntegral.integral_hasDerivAt_right (slope_continuous.intervalIntegrable 0 u)
    slope_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter slope_continuous.continuousAt

theorem phi_deriv (_hu : u ∈ Icc (0:ℝ) (Real.log 2)) : HasDerivAt phi (slope u) u :=
  phi_deriv_all u

theorem phi_continuous : Continuous phi :=
  continuous_iff_continuousAt.mpr fun x => (phi_deriv_all x).continuousAt

theorem edge_deriv (hu : u ∈ Icc (0:ℝ) (Real.log 2)) (a : ℝ) :
    HasDerivAt (edge a) ((a-u)*midRequired u) u := by
  convert (phi_deriv hu).add (((hasDerivAt_id' u).const_sub a).mul (slope_deriv hu)) using 1
  · rfl
  · ring

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]
@[simp] theorem slope_zero : slope 0 = 0.10 - midMass := by simp [slope]

theorem edge_integral (hu : u ∈ Icc (0:ℝ) (Real.log 2)) (a : ℝ) :
    edge a u = a * (0.10 - midMass) + ∫ t in (0:ℝ)..u, (a-t)*midRequired t := by
  have h : Continuous (fun t : ℝ => (a-t)*midRequired t) :=
    (continuous_const.sub continuous_id').mul required_continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := edge a) ?_
    (h.intervalIntegrable _ _)]
  · simp [edge]
  · intro x hx
    rw [uIcc_of_le hu.1] at hx
    exact edge_deriv ⟨hx.1, hx.2.trans hu.2⟩ a

private theorem curve_measurable : Measurable midCurve := by
  unfold midCurve
  exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

/-- Apply a continuous nonnegative envelope g on the entire certificate
interval, with f ≤ g needed only on the shorter integration interval. -/
private theorem weighted_bound (hu : u ∈ Icc (0:ℝ) (Real.log 2))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ t ∈ Icc (0:ℝ) 0.6932, 0 ≤ g t)
    (hfg : ∀ t ∈ Icc (0:ℝ) u, 0 ≤ f t ∧ f t ≤ g t) :
    0 ≤ (∫ t in (0:ℝ)..u, f t * midRequired t) ∧
      (∫ t in (0:ℝ)..u, f t * midRequired t) ≤
        ∫ t in Ioc (0:ℝ) 0.6932, g t * midCurve t := by
  have hsub : Ioc (0:ℝ) u ⊆ Ioc 0 0.6932 :=
    Ioc_subset_Ioc_right (by linarith only [hu.2, Real.log_two_lt_d9])
  have hgn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 0.6932), 0 ≤ g t * midCurve t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    exact mul_nonneg (hg0 t ht') (midCurve_bounds ht').1
  have hi : IntegrableOn (fun t => g t * midCurve t) (Ioc (0:ℝ) 0.6932) volume := by
    have hgi : IntegrableOn g (Ioc (0:ℝ) 0.6932) volume :=
      hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (Integrable.mul_const hgi (midRequired 0.6932)).mono_nonneg
      (hg.measurable.mul curve_measurable).aestronglyMeasurable hgn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    exact mul_le_mul_of_nonneg_left (midCurve_bounds ht').2.2 (hg0 t ht')
  have hf' : IntegrableOn (fun t => f t * midRequired t) (Ioc (0:ℝ) u) volume :=
    (hf.mul required_continuous).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hu.1]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    exact mul_nonneg (hfg t (Ioc_subset_Icc_self ht)).1 (le_max_left _ _)
  · refine (setIntegral_mono_on hf' (hi.mono_set hsub) measurableSet_Ioc ?_).trans
      (setIntegral_mono_set hi hgn (Filter.Eventually.of_forall fun _ ht => hsub ht))
    intro t ht
    have ht' := Ioc_subset_Icc_self (hsub ht)
    exact mul_le_mul (hfg t (Ioc_subset_Icc_self ht)).2 (midCurve_bounds ht').2.1
      (le_max_left _ _) (hg0 t ht')

theorem slope_le (hu : u ∈ Icc (0:ℝ) (Real.log 2)) : slope u ≤ 0.10 := by
  have h := (weighted_bound hu (continuous_const (y := (1:ℝ)))
    (continuous_const (y := (1:ℝ))) (fun _ _ => zero_le_one)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)).2
  simp only [one_mul] at h
  unfold slope midMass
  linarith only [h]

private theorem lower_step (hu : u ∈ Icc (0:ℝ) (Real.log 2)) :
    upper-midIn ≤ edge (-0.173) u ∧ edge (-0.173) u ≤ upper := by
  have hc : Continuous (fun t : ℝ => 0.173+t) := continuous_const.add continuous_id'
  have h := weighted_bound hu hc hc (fun _ ht => by linarith only [ht.1])
    (fun _ ht => ⟨by linarith only [ht.1], le_rfl⟩)
  have he : edge (-0.173) u = upper -
      ∫ t in (0:ℝ)..u, (0.173+t)*midRequired t := by
    rw [edge_integral hu, upper, show (fun t : ℝ => (-0.173-t)*midRequired t) =
      (fun t : ℝ => -((0.173+t)*midRequired t)) by ext; ring,
      intervalIntegral.integral_neg]
    ring
  rw [he, midIn]
  exact ⟨sub_le_sub_left h.2 _, sub_le_self _ h.1⟩

private theorem upper_step (hu : u ∈ Icc (0:ℝ) (Real.log 2)) :
    upper-midIn ≤ edge (Real.log 2) u ∧ edge (Real.log 2) u ≤ upper := by
  have hf : Continuous (fun t : ℝ => Real.log 2-t) := continuous_const.sub continuous_id'
  have hg : Continuous (fun t : ℝ => 0.6932-t) := continuous_const.sub continuous_id'
  have h := weighted_bound hu hf hg (fun _ ht => sub_nonneg.mpr ht.2)
    (fun _ ht => ⟨sub_nonneg.mpr (ht.2.trans hu.2),
      sub_le_sub (by linarith only [Real.log_two_lt_d9]) le_rfl⟩)
  obtain ⟨_, ho, hi, _⟩ := mid_reserve
  rw [edge_integral hu, upper]
  have h' : (∫ t in (0:ℝ)..u, (Real.log 2-t)*midRequired t) ≤ midOut := h.2
  constructor <;> linarith only [h.1, h', ho, hi]

/-- The cost is affine in the instantaneous displacement rate. Both
endpoint steps are admissible, so no intermediate step costs more. -/
theorem edge_bounds (hu : u ∈ Icc (0:ℝ) (Real.log 2)) {a : ℝ} (ha : Step a) :
    upper-midIn ≤ edge a u ∧ edge a u ≤ upper := by
  obtain ⟨hl, hl'⟩ := lower_step hu
  obtain ⟨hr, hr'⟩ := upper_step hu
  unfold edge at *
  rcases le_total 0 (slope u) with h | h
  · exact ⟨hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub ha.1 le_rfl) h) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub ha.2 le_rfl) h) _).trans hr'⟩
  · exact ⟨hr.trans (add_le_add_right (mul_le_mul_of_nonpos_right
      (sub_le_sub ha.2 le_rfl) h) _),
      (add_le_add_right (mul_le_mul_of_nonpos_right (sub_le_sub ha.1 le_rfl) h) _).trans hl'⟩

end JointEntropy.Ten.Comp
