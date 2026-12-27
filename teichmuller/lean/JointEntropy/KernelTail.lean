import JointEntropy.KernelCosts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Pulling the projection cost down to a physical height.
The primitive extends continuously to zero. Its derivative is used only
at strictly positive heights, including when the lower limit is zero. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid

variable {p Z v : ℝ}

theorem shade_nonneg (hp : 1 < p) (hZ : 0 ≤ Z) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ shade p Z x :=
  sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (mul_nonneg hZ (Real.rpow_nonneg hx _)))
    (neg_nonpos.mpr (gamma_pos hp).le))

private def tailPrimitive (p Z t : ℝ) := t - (t^p+Z)^(1/p)

private theorem tail_factor (hp : 1 < p) (hZ : 0 ≤ Z) {t : ℝ} (ht : 0 < t) :
    disc p (Z*(1/t)^p) = (t^p+Z)^(1/p-1) * t^(p-1) := by
  have hp0 := zero_lt_one.trans hp
  have ht' := Real.rpow_pos_of_pos ht p
  have hpow : 1 + Z*(1/t)^p = (t^p+Z)/t^p := by
    rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow]
    field_simp
  rw [disc, hpow, gamma, neg_sub, Real.div_rpow (by positivity) ht'.le,
    ← Real.rpow_mul ht.le, show p*(1/p-1) = -(p-1) by field_simp; ring,
    Real.rpow_neg ht.le, div_inv_eq_mul]

private theorem tail_deriv (hp : 1 < p) (hZ : 0 ≤ Z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tailPrimitive p Z) (shade p Z (1/t)) t := by
  have hp0 := zero_lt_one.trans hp
  have ht' := Real.rpow_pos_of_pos ht p
  have hd := (((hasDerivAt_id' t).rpow_const (p := p) (.inl ht.ne')).add_const Z).rpow_const
    (p := 1/p) (.inl (add_pos_of_pos_of_nonneg ht' hZ).ne')
  rw [shade, tail_factor hp hZ ht]
  convert (hasDerivAt_id' t).sub hd using 1
  · rfl
  · field_simp

private theorem tail_limit (hp : 1 < p) (hZ : 0 ≤ Z) :
    Tendsto (tailPrimitive p Z) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp
  have hb : Tendsto (fun t : ℝ => -Z * t^(-(p-1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul (-Z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have ht' := Real.rpow_pos_of_pos ht p
    have heq : (t^p + Z)^(1/p) = t * (1+Z/t^p)^(1/p) := by
      rw [show 1+Z/t^p = (t^p+Z)/t^p by field_simp,
        Real.div_rpow (by positivity) ht'.le, one_div, Real.rpow_rpow_inv ht.le hp0.ne',
        mul_div_cancel₀ _ ht.ne']
    have h := Real.rpow_le_self_of_one_le (le_add_of_nonneg_right
      (div_nonneg hZ ht'.le)) ((div_le_one hp0).mpr hp.le)
    rw [tailPrimitive, heq, show -(p-1) = 1-p by ring, Real.rpow_sub ht, Real.rpow_one]
    refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h ht.le) t)
    exact le_of_eq (by ring)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h := Real.rpow_le_rpow (Real.rpow_nonneg ht.le p)
      (le_add_of_nonneg_right hZ) (by positivity : 0 ≤ 1/p)
    rw [one_div, Real.rpow_rpow_inv ht.le hp0.ne'] at h
    rw [tailPrimitive, one_div]
    exact sub_nonpos.mpr h

/-- Exact tail integral of the height kernel. In particular the case
v = 0 gives the cost of the bottom without a separate normalization. -/
theorem shade_tail (hp : 1 < p) (hZ : 0 ≤ Z) (hv : 0 ≤ v) :
    IntegrableOn (fun t => shade p Z (1/t)) (Ioi v) ∧
      (∫ t in Ioi v, shade p Z (1/t)) = (v^p+Z)^(1/p)-v := by
  have hp0 := zero_lt_one.trans hp
  have hc : Continuous (tailPrimitive p Z) :=
    continuous_id'.sub (((continuous_id'.rpow_const (fun _ => .inr hp0.le)).add
      continuous_const).rpow_const (fun _ => .inr (by positivity)))
  have hd (x : ℝ) (hx : x ∈ Ioi v) :=
    tail_deriv hp hZ (hv.trans_lt (mem_Ioi.mp hx))
  have hn (x : ℝ) (hx : x ∈ Ioi v) : 0 ≤ shade p Z (1/x) :=
    shade_nonneg hp hZ (one_div_nonneg.mpr (hv.trans (mem_Ioi.mp hx).le))
  have hi := integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd hn (tail_limit hp hZ)
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi (tail_limit hp hZ),
    tailPrimitive]
  ring

end JointEntropy.Grid
