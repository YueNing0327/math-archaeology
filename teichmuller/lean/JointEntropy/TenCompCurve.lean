import JointEntropy.TenCompDefs
import JointEntropy.TenRate
import JointEntropy.TenGrowth
import JointEntropy.TenPrice
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The translated ten-dimensional price is differentiated under the integral.
Its excess slope obeys a pointwise exponential comparison. Since the bound
is affine in the slope, integration preserves the comparison exactly. -/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp

variable {r : ℝ} {w : ℝ → ℝ} {A : Set ℝ}

private def extra (r x : ℝ) := positiveSlope 1.431 x + rate r (-x)

/-- On the negative side the positive premium is zero at the earlier
argument. On the positive side the rate is zero there, so the excess
slope can only increase. These arguments also allow crossing zero. -/
private theorem extra_model (hr : admissible r) {x y : ℝ} (h : x ≤ y) :
    decay 1 (extra r x) (y-x) ≤ extra r y := by
  rcases le_total x 0 with hx | hx
  · have hp : positiveSlope 1.431 x = 0 := by
      rw [positiveSlope, max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
      norm_num
    have hm := rate_model hr (neg_le_neg h)
    rw [neg_sub_neg] at hm
    rw [extra, hp, zero_add]
    exact le_trans hm (le_add_of_nonneg_left (positiveSlope_mem (by norm_num) y).1)
  · have hz : rate r (-x) = 0 := by
      rw [rate, max_eq_right (by linarith only [hx, (T_bounds hr).1]),
        mul_zero, Real.exp_zero, sub_self, zero_div, min_eq_right (by linarith only [hr.1])]
    have he : 1 ≤ Real.exp ((1.58/3.125)*(y-x)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    have hn : 0 ≤ 1-1.58*positiveSlope 1.431 x := by
      linarith only [(positiveSlope_mem (by norm_num : (1:ℝ) ≤ 1.431) x).2]
    rw [extra, hz, add_zero]
    refine le_trans ?_ ((positiveSlope_mono 1.431 h).trans
      (le_add_of_nonneg_right (rate_mem hr (-y)).1))
    rw [decay, div_le_iff₀ (by norm_num)]
    exact (sub_le_sub_left (le_mul_of_one_le_right hn he) _).trans_eq (by ring)

private theorem decay_integral {g : ℝ → ℝ} (hfa : volume A ≠ ⊤) (hg : IntegrableOn g A)
    (h : ℝ) :
    IntegrableOn (fun z => decay 1 (g z) h) A ∧
      (∫ z in A, decay 1 (g z) h) = decay (volume.real A) (∫ z in A, g z) h := by
  let a := Real.exp ((1.58/3.125)*h)
  let b := (1-a)/1.58
  have hf (l m : ℝ) : decay l m h = m*a + l*b := by unfold decay b a; ring
  have hc : Integrable (fun _ => b) (volume.restrict A) := integrableOn_const hfa
  simp only [hf, one_mul]
  refine ⟨(hg.integrable.mul_const a).add hc, ?_⟩
  rw [integral_add (hg.integrable.mul_const a) hc, integral_mul_const,
    setIntegral_const, smul_eq_mul]

theorem curve_integrable (hr : admissible r) (_hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => price r (t+w y)) A := by
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have hone : Integrable (fun _ => (1:ℝ)) (volume.restrict A) := integrableOn_const hfa
  refine (hone.add (ht.abs.const_mul 3)).mono'
    ((price_continuous hr).comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact abs_price_le hr _

private theorem curve_slope (hr : admissible r) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) {x y : ℝ} (h : x ≤ y) :
    volume.real A * (y-x) ≤ curve r w A y - curve r w A x ∧
    curve r w A y - curve r w A x ≤ 1.431 * volume.real A * (y-x) := by
  have hi := fun t => (curve_integrable hr hA hfa hw t).integrable
  let d (z : ℝ) := price r (y+w z) - price r (x+w z)
  have hd : Integrable d (volume.restrict A) := (hi y).sub (hi x)
  have step (z : ℝ) : y-x ≤ d z ∧ d z ≤ 1.431*(y-x) := by
    have hxy : x+w z ≤ y+w z := by linarith only [h]
    constructor
    · unfold d price
      linarith only [positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.431) hxy,
        B_mono hr (neg_le_neg hxy)]
    · unfold d
      linarith only [price_slope_le hr hxy]
  have H₁ : (∫ _ in A, y-x) ≤ ∫ z in A, d z :=
    integral_mono (integrableOn_const hfa) hd (fun z => (step z).1)
  have H₂ : (∫ z in A, d z) ≤ ∫ _ in A, 1.431*(y-x) :=
    integral_mono hd (integrableOn_const hfa) (fun z => (step z).2)
  rw [setIntegral_const, smul_eq_mul] at H₁ H₂
  rw [curve, curve, ← integral_sub (hi y) (hi x)]
  exact ⟨H₁, H₂.trans_eq (by ring)⟩

private theorem curve_diff (hr : admissible r) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => extra r (t+w y)) A ∧
    HasDerivAt (curve r w A) (volume.real A + ∫ y in A, extra r (t+w y)) t := by
  have hi := fun u => (curve_integrable hr hA hfa hw u).integrable
  have hc : Continuous (fun u => 1 + extra r u) :=
    continuous_const.add ((positiveSlope_continuous _).add
      ((rate_continuous r).comp continuous_id'.neg))
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have hb (u : ℝ) : ‖1 + extra r u‖ ≤ (1.431:ℝ) := by
    have hu : extra r u ∈ Icc 0 0.431 := price_extra hr u
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one hu.1)]
    linarith only [hu.2]
  have hd (y u : ℝ) : HasDerivAt (fun x => price r (x+w y)) (1 + extra r (u+w y)) u := by
    simpa only [Function.comp_def, extra, mul_one, add_assoc] using
      (price_deriv hr (u+w y)).comp u ((hasDerivAt_id' u).add_const (w y))
  obtain ⟨hI,hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => price r (x+w y)) (F' := fun x y => 1 + extra r (x+w y))
    (bound := fun _ => (1.431:ℝ)) (x₀ := t) (s := univ) Filter.univ_mem
    (.of_forall fun x => (hi x).aestronglyMeasurable) (hi t)
    (hc.comp_aestronglyMeasurable ht.aestronglyMeasurable)
    (.of_forall fun y u _ => hb (u+w y)) (integrableOn_const hfa)
    (.of_forall fun y u _ => hd y u)
  have hone : Integrable (fun _ => (1:ℝ)) (volume.restrict A) := integrableOn_const hfa
  have he : Integrable (fun y => extra r (t+w y)) (volume.restrict A) := by
    convert hI.sub hone using 1
    funext y
    exact (add_sub_cancel_left (1:ℝ) _).symm
  rw [integral_add hone he, setIntegral_const, smul_eq_mul, mul_one] at hD
  exact ⟨he, hD⟩

theorem curve_profile (hr : admissible r) (hA : MeasurableSet A) (hfa : volume A ≠ ⊤)
    (hw : IntegrableOn w A) : Profile (volume.real A) (curve r w A) := by
  have hd := curve_diff hr hA hfa hw
  have he (x : ℝ) := (hd x).2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  refine ⟨measureReal_nonneg, fun h => (curve_slope hr hA hfa hw h).1,
    fun h => (curve_slope hr hA hfa hw h).2, ?_, ?_⟩
  · intro x
    rw [he x]
    exact (hd x).2.hasDerivWithinAt
  · intro x y h
    obtain ⟨hi,hc⟩ := decay_integral hfa (hd x).1 (y-x)
    rw [he x, he y, add_sub_cancel_left, add_sub_cancel_left, ← hc]
    refine integral_mono hi (hd y).1 fun z => ?_
    have hm := extra_model hr (add_le_add_left h (w z))
    rwa [add_sub_add_right_eq_sub] at hm

end JointEntropy.Ten.Comp

