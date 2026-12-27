import JointEntropy.PairDefs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A physical label shifts the two arguments of a pair equally.
The defect paid on the integrated curve is therefore exactly the
pointwise allowance times the measure of the paired block. -/

open MeasureTheory Set
namespace JointEntropy.Pairing

variable {P : Plan} {φ m w : ℝ → ℝ} {A : Set ℝ}

theorem Controlled.secant (hc : Controlled P φ m) {x y : ℝ} (h : x ≤ y) :
    y-x ≤ φ y - φ x ∧ φ y - φ x ≤ (1+P.M)*(y-x) := by
  rcases h.eq_or_lt with h | h
  · simp [h]
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hc.2.1 t).continuousAt
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope φ (fun u => 1+m u) h
    hφ.continuousOn (fun u _ => hc.2.1 u)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp ht]
  exact ⟨le_mul_of_one_le_left (sub_nonneg.mpr h.le) (le_add_of_nonneg_right (hc.2.2.1 t).1),
    mul_le_mul_of_nonneg_right (add_le_add_right (hc.2.2.1 t).2 1) (sub_nonneg.mpr h.le)⟩

theorem Controlled.growth_bound (hc : Controlled P φ m) (x : ℝ) :
    |φ x| ≤ |φ 0| + (1+P.M)*|x| := by
  have hb : |φ x - φ 0| ≤ (1+P.M)*|x| := by
    rcases le_total 0 x with h | h
    · have hs := hc.secant h
      rw [abs_of_nonneg (le_trans (sub_nonneg.mpr h) hs.1), abs_of_nonneg h]
      simpa only [sub_zero] using hs.2
    · have hs := hc.secant h
      rw [abs_sub_comm, abs_of_nonneg (le_trans (sub_nonneg.mpr h) hs.1), abs_of_nonpos h]
      simpa only [zero_sub] using hs.2
  calc
    _ = |φ 0 + (φ x - φ 0)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hb _)

theorem curve_integrable (hc : Controlled P φ m) (_hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => φ (t+w y)) A := by
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have h0 : Integrable (fun _ => |φ 0|) (volume.restrict A) := integrableOn_const hfa
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hc.2.1 u).continuousAt
  refine (h0.add (ht.abs.const_mul (1+P.M))).mono'
    (hφ.comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact hc.growth_bound _

private theorem curve_slope (hc : Controlled P φ m) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) {x y : ℝ} (h : x ≤ y) :
    volume.real A*(y-x) ≤ curve φ w A y - curve φ w A x ∧
    curve φ w A y - curve φ w A x ≤ (1+P.M)*volume.real A*(y-x) := by
  have hi := fun t => (curve_integrable hc hA hfa hw t).integrable
  let d (z : ℝ) := φ (y+w z) - φ (x+w z)
  have hd : Integrable d (volume.restrict A) := (hi y).sub (hi x)
  have step (z : ℝ) : y-x ≤ d z ∧ d z ≤ (1+P.M)*(y-x) := by
    simpa only [add_sub_add_right_eq_sub] using hc.secant (add_le_add_left h (w z))
  have H₁ : (∫ _ in A, y-x) ≤ ∫ z in A, d z :=
    integral_mono (integrableOn_const hfa) hd (fun z => (step z).1)
  have H₂ : (∫ z in A, d z) ≤ ∫ _ in A, (1+P.M)*(y-x) :=
    integral_mono hd (integrableOn_const hfa) (fun z => (step z).2)
  rw [setIntegral_const, smul_eq_mul] at H₁ H₂
  rw [curve, curve, ← integral_sub (hi y) (hi x)]
  exact ⟨H₁, H₂.trans_eq (by ring)⟩

private theorem curve_diff (hc : Controlled P φ m) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => m (t+w y)) A ∧
    HasDerivAt (curve φ w A) (volume.real A + ∫ y in A, m (t+w y)) t := by
  have hi := fun u => (curve_integrable hc hA hfa hw u).integrable
  have hmc : Continuous (fun u => 1 + m u) := continuous_const.add hc.1
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have hb (u : ℝ) : ‖1 + m u‖ ≤ 1+P.M := by
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (hc.2.2.1 u).1)]
    exact add_le_add_right (hc.2.2.1 u).2 _
  have hd (y u : ℝ) : HasDerivAt (fun x => φ (x+w y)) (1 + m (u+w y)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hc.2.1 (u+w y)).comp u ((hasDerivAt_id' u).add_const (w y))
  obtain ⟨hI,hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => φ (x+w y)) (F' := fun x y => 1 + m (x+w y))
    (bound := fun _ => 1+P.M) (x₀ := t) (s := univ) Filter.univ_mem
    (.of_forall fun x => (hi x).aestronglyMeasurable) (hi t)
    (hmc.comp_aestronglyMeasurable ht.aestronglyMeasurable)
    (.of_forall fun y u _ => hb (u+w y)) (integrableOn_const hfa)
    (.of_forall fun y u _ => hd y u)
  have hone : Integrable (fun _ => (1:ℝ)) (volume.restrict A) := integrableOn_const hfa
  have he : Integrable (fun y => m (t+w y)) (volume.restrict A) := by
    convert hI.sub hone using 1
    funext y
    exact (add_sub_cancel_left (1:ℝ) _).symm
  rw [integral_add hone he, setIntegral_const, smul_eq_mul, mul_one] at hD
  exact ⟨he, hD⟩

theorem curve_profile (hc : Controlled P φ m) (hA : MeasurableSet A) (hfa : volume A ≠ ⊤)
    (hw : IntegrableOn w A) : Profile P (volume.real A) (curve φ w A) := by
  have hd := curve_diff hc hA hfa hw
  have he (t : ℝ) := (hd t).2.deriv
  refine ⟨measureReal_nonneg, fun h => (curve_slope hc hA hfa hw h).1,
    fun h => (curve_slope hc hA hfa hw h).2, ?_, ?_⟩
  · intro t
    rw [he t]
    exact (hd t).2
  · intro z x y a b h
    have hpair (v : ℝ) : Pair P.d z x y (a+w v) (b+w v) :=
      ⟨h.hz, h.hx, h.hy, h.gap, add_le_add_left h.move _,
        by rw [add_sub_add_right_eq_sub]; exact h.displacement⟩
    have ha := (hd a).1.integrable.const_mul x
    have hb := (hd b).1.integrable.const_mul (Real.exp (-z)*y)
    have hi : (∫ v in A, x*m (a+w v) - Real.exp (-z)*y*m (b+w v)) ≤ ∫ _ in A, z+P.μ :=
      integral_mono (ha.sub hb) (integrableOn_const hfa) fun v => hc.2.2.2 (hpair v)
    rw [integral_sub ha hb, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul] at hi
    rw [he a, he b, add_sub_cancel_left, add_sub_cancel_left]
    exact hi

end JointEntropy.Pairing

