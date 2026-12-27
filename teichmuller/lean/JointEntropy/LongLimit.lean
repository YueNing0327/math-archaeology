import JointEntropy.LongDefs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! norm-frontier/long-cycle.md §2. We can choose the two parameters in
reverse order. For each d > 0, differentiate p(p+1)vd times the exact cost
excess at c = 0. This gives an elementary function of d, zero at d = 0
and with derivative p v (B - h_p(v)). No exchange of limits is needed. -/

noncomputable section
namespace Teichmuller
open MeasureTheory Set Filter
open scoped Topology Interval

variable {p z a c x d v B b : ℝ}

private theorem pole_continuous_x (hp : 1 < p) (c z : ℝ) :
    Continuous (pole p c z) := by
  have h := zero_lt_one.trans hp
  exact (continuous_const.add (continuous_const.mul
    (continuous_id'.abs.rpow_const fun _ => Or.inr h.le))).rpow_const
      fun _ => Or.inr (by positivity)

private def poleC (p c z x : ℝ) : ℝ :=
  |x|^p * (1/p) * (|z|^p+c*|x|^p)^(1/p-1)

private theorem pole_base_lower (hp : 1 < p) (hz : 1 ≤ z)
    (hx : x ∈ Icc (0:ℝ) 1) (hc : -(1/2) < c) :
    (1/2:ℝ) ≤ |z|^p+c*|x|^p := by
  have hp0 := zero_lt_one.trans hp
  have h₁ := Real.one_le_rpow (hz.trans (le_abs_self z)) hp0.le
  have h₂ := Real.rpow_le_one (abs_nonneg x) (by rw [abs_of_nonneg hx.1]; exact hx.2) hp0.le
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hc.le
    (Real.rpow_nonneg (abs_nonneg x) p)]

private theorem pole_deriv_c (hp : 1 < p) (hz : 1 ≤ z)
    (hx : x ∈ Icc (0:ℝ) 1) (hc : -(1/2) < c) :
    HasDerivAt (fun c => pole p c z x) (poleC p c z x) c := by
  have h : 0 < |z|^p+c*|x|^p :=
    lt_of_lt_of_le (by norm_num) (pole_base_lower hp hz hx hc)
  have hd := ((hasDerivAt_id' c).mul_const (|x|^p)).const_add (|z|^p)
  simpa only [pole, poleC, one_mul] using hd.rpow_const (p := 1/p) (Or.inl h.ne')

private theorem poleC_zero (hp : 1 < p) (hz : 1 ≤ z) (x : ℝ) :
    poleC p 0 z x = z^(1-p)/p * |x|^p := by
  have hp0 := zero_lt_one.trans hp
  have hz0 := zero_lt_one.trans_le hz
  rw [poleC, zero_mul, add_zero, abs_of_pos hz0, ← Real.rpow_mul hz0.le,
    show p*(1/p-1) = 1-p by field_simp]
  ring

/-- Uniform domination for c > -1/2 on all relevant integration intervals. -/
private theorem pole_integral_deriv (hp : 1 < p) (hz : 1 ≤ z) (ha : a ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun c => ∫ x in a..1, pole p c z x)
      (z^(1-p)/p * ((1-a^(p+1))/(p+1))) 0 := by
  have hp0 := zero_lt_one.trans hp
  let C : ℝ := 1/p * (1/2:ℝ)^(1/p-1)
  have hmeas : Continuous (poleC p 0 z) := by
    change Continuous (fun x : ℝ => poleC p 0 z x)
    simp_rw [poleC_zero hp hz]
    exact continuous_const.mul (continuous_id'.abs.rpow_const fun _ => Or.inr hp0.le)
  have hbound : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a 1 →
      ∀ c ∈ Ioi (-(1/2) : ℝ), ‖poleC p c z x‖ ≤ C := by
    filter_upwards with x
    rw [uIoc_of_le ha.2]
    intro hx c hc
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hx.1.le, hx.2⟩
    have hbase := pole_base_lower hp hz hx' hc
    have hpos : 0 < |z|^p+c*|x|^p := lt_of_lt_of_le (by norm_num) hbase
    have hq := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2) hbase
      (sub_nonpos.mpr ((div_le_one hp0).mpr hp.le))
    have hx1 := Real.rpow_le_one (abs_nonneg x)
      (show |x| ≤ 1 by rw [abs_of_nonneg hx'.1]; exact hx'.2) hp0.le
    rw [poleC, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) hx1) hq
      (Real.rpow_nonneg hpos.le _) (by positivity)
  have hd : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a 1 →
      ∀ c ∈ Ioi (-(1/2) : ℝ), HasDerivAt (fun c => pole p c z x) (poleC p c z x) c := by
    filter_upwards with x
    rw [uIoc_of_le ha.2]
    exact fun hx _ hc => pole_deriv_c hp hz ⟨ha.1.trans hx.1.le, hx.2⟩ hc
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun c => pole p c z) (F' := fun c => poleC p c z) (bound := fun _ => C)
    (Ioi_mem_nhds (by norm_num : -(1/2:ℝ) < 0))
    (.of_forall fun c => (pole_continuous_x hp c z).aestronglyMeasurable)
    ((pole_continuous_x hp 0 z).intervalIntegrable _ _) hmeas.aestronglyMeasurable
    hbound intervalIntegrable_const hd).2
  have hi : (∫ x in a..1, poleC p 0 z x) = z^(1-p)/p * ((1-a^(p+1))/(p+1)) := by
    calc
      _ = ∫ x in a..1, z^(1-p)/p * x^p := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha.2] at hx
        rw [poleC_zero hp hz, abs_of_nonneg (ha.1.trans hx.1)]
      _ = _ := by rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < p)), Real.one_rpow]
  rwa [hi] at h

private theorem pole_zero_c (hp : 1 < p) (hz : 0 ≤ z) (x : ℝ) :
    pole p 0 z x = z := by
  rw [pole, zero_mul, add_zero, abs_of_nonneg hz, one_div,
    Real.rpow_rpow_inv hz (zero_lt_one.trans hp).ne']

private theorem step_zero_c (hp : 1 < p) (hv : 0 < v) (hd : 0 < d) (B b : ℝ) :
    stepExcess p 0 v B b d = 0 := by
  unfold stepExcess edgeRate poleMean
  simp_rw [pole_zero_c hp zero_le_one, pole_zero_c hp (show 0 ≤ 1+d by positivity),
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private def shape (p v B b d : ℝ) :=
  ((1+d)^(1-p)-1) * (1-(1-v)^(p+1)) - v*d + p*v*d*(B+1+d/b)

private theorem step_deriv_c (hp : 1 < p) (hv : v ∈ Ioo (0:ℝ) 1)
    (hd : 0 < d) (B b : ℝ) :
    HasDerivAt (fun c => p*(p+1)*v*d * stepExcess p c v B b d) (shape p v B b d) 0 := by
  have hp0 := zero_lt_one.trans hp
  have hv0 := hv.1
  have ha : 1-v ∈ Icc (0:ℝ) 1 := ⟨(sub_pos.mpr hv.2).le, sub_le_self _ hv.1.le⟩
  have hmean : HasDerivAt (fun c => poleMean p c 1) (1/p * (1/(p+1))) 0 := by
    simpa only [poleMean, one_mul, Real.one_rpow, Real.zero_rpow
      (show p + 1 ≠ 0 by positivity), sub_zero] using
        pole_integral_deriv hp (le_refl (1:ℝ)) (left_mem_Icc.mpr zero_le_one)
  have hpoint : HasDerivAt (fun c => pole p c 1 1) (1/p) 0 := by
    have h := pole_deriv_c hp (le_refl (1:ℝ)) (right_mem_Icc.mpr zero_le_one)
      (by norm_num : -(1/2:ℝ) < 0)
    rwa [poleC_zero hp (le_refl _), abs_one, Real.one_rpow, Real.one_rpow, mul_one] at h
  have htop := ((pole_integral_deriv hp (show 1 ≤ 1+d by linarith) ha).sub
    (pole_integral_deriv hp (le_refl (1:ℝ)) ha)).div_const (v*d)
  have ht := ((htop.sub hmean).add ((hpoint.sub hmean).mul_const (B+1+d/b))).const_mul
    (p*(p+1)*v*d)
  convert ht using 1
  · funext c
    unfold stepExcess edgeRate
    rw [intervalIntegral.integral_sub ((pole_continuous_x hp c (1+d)).intervalIntegrable _ _)
      ((pole_continuous_x hp c 1).intervalIntegrable _ _)]
    rfl
  · rw [shape, Real.one_rpow]
    field_simp
    ring

private theorem shape_deriv (hp : 1 < p) (hv : v ∈ Ioo (0:ℝ) 1) (B : ℝ) (hb : 0 < b) :
    HasDerivAt (shape p v B b) (p*v*(B-JointEntropy.heightFactor p v)) 0 := by
  have hp0 := zero_lt_one.trans hp
  have hv0 := hv.1
  have h := hasDerivAt_id' (0:ℝ)
  have h₁ := ((h.const_add 1).rpow_const (p := 1-p) (Or.inl (by norm_num))).sub_const 1
  have h₂ := ((h₁.mul_const (1-(1-v)^(p+1))).sub (h.const_mul v)).add
    ((h.const_mul (p*v)).mul ((h.div (hasDerivAt_const (0:ℝ) b) hb.ne').const_add (B+1)))
  convert h₂ using 1
  · rfl
  · simp only [Pi.div_apply, zero_div, add_zero, mul_zero, zero_mul,
      Real.one_rpow, JointEntropy.heightFactor, Real.rpow_add_one (sub_pos.mpr hv.2).ne']
    field_simp
    ring

private theorem negative_near_zero {f : ℝ → ℝ} {s : ℝ} (hf : HasDerivAt f s 0)
    (hf0 : f 0 = 0) (hs : s < 0) : ∃ x : ℝ, 0 < x ∧ f x < 0 := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually (eventually_lt_nhds hs)
  have hx : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx0, hsl⟩ := (hx.and h).exists
  rw [slope_def_field, hf0, sub_zero, sub_zero, div_lt_iff₀ hx0, zero_mul] at hsl
  exact ⟨x, hx0, hsl⟩

/-- Every strict failure of the scalar test yields actual positive parameters
for which the finite step, not only its first variation, is cheaper. -/
theorem step_parameters {p v B b : ℝ} (hp : 1 < p) (hv : v ∈ Ioo (0:ℝ) 1) (hb : 0 < b)
    (h : B < JointEntropy.heightFactor p v) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ stepExcess p c v B b d < 0 := by
  have hp0 := zero_lt_one.trans hp
  have hv0 := hv.1
  have h₁ : shape p v B b 0 = 0 := by simp [shape]
  obtain ⟨d, hd, hn⟩ := negative_near_zero (shape_deriv hp hv B hb) h₁
    (mul_neg_of_pos_of_neg (mul_pos hp0 hv0) (sub_neg.mpr h))
  obtain ⟨c, hc, hs⟩ := negative_near_zero (step_deriv_c hp hv hd B b)
    (by rw [step_zero_c hp hv0 hd, mul_zero]) hn
  exact ⟨c, d, hc, hd, neg_of_mul_neg_right hs (by positivity)⟩

end Teichmuller
end
