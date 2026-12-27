import JointEntropy.TenCompDefs
import JointEntropy.TenCompPhi
import JointEntropy.TenMixed
import JointEntropy.CompAxis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The ten-dimensional compressed model has a variable curvature.
The exponential decay is kept exactly during differentiation. A secant
estimate on exp controls even long paths, where the incoming slope
may become negative before being rescaled. -/
noncomputable section
open Set
namespace JointEntropy.Ten.Comp

variable {l d a b t m : ℝ}

private def scaledSlope (l d b m s : ℝ) : ℝ :=
  l/(l+s)*decay 1 m (axis l d b s-tag l d)

private def curvature (l d b m s : ℝ) : ℝ :=
  l/(l+s)*Q (decay 1 m (axis l d b s-tag l d))

private def modelDerivative (l d a b m s : ℝ) : ℝ :=
  let u := ratio l d b s
  let x := 1+u-a
  let y := 1+u-b
  (1 + midRequired u*(1-x)*(1-y) -
    ((x+y-1)*scaledSlope l d b m s + x*y*curvature l d b m s)) / (l+s)

private theorem exp_secant (z : ℝ) :
    Real.exp ((1.58/3.125)*z) ≤ 1-1.58/3.125+(1.58/3.125)*Real.exp z := by
  have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ z)
    (by norm_num : (0:ℝ) ≤ 1-1.58/3.125) (by norm_num : (0:ℝ) ≤ 1.58/3.125)
    (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using he

private theorem scaled_bounds {r z : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (he : r * Real.exp z ≤ 2) (hm : m ∈ Icc (0:ℝ) 0.431) :
    r * decay 1 m z ∈ Icc (-1:ℝ) 0.431 ∧
      r * Q (decay 1 m z) ∈ Icc (0:ℝ) (Q (r * decay 1 m z)) := by
  have hp : 0 ≤ 1-1.58*m := by linarith only [hm.2]
  have hu : decay 1 m z ≤ m := by
    rw [decay, div_le_iff₀ (by norm_num)]
    have h := Real.one_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.58/3.125) hz)
    linarith only [le_mul_of_one_le_right hp h]
  have hl : -1 ≤ r * decay 1 m z := by
    have h₁ := mul_le_mul_of_nonneg_left (exp_secant z) hr.1
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos ((1.58/3.125)*z)).le
        (by linarith only [hm.1] : 1-1.58*m ≤ 1)) hr.1
    rw [decay, ← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith only [h₁, h₂, he, hr.1]
  refine ⟨⟨hl, (mul_le_mul_of_nonneg_left hu hr.1).trans
    ((mul_le_of_le_one_left hm.1 hr.2).trans hm.2)⟩, ?_, ?_⟩
  · exact mul_nonneg hr.1 (div_nonneg (by linarith only [hu, hm.2]) (by norm_num))
  · unfold Q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hr.2]) (by norm_num)

private theorem model_bounds (hl : 0 < l) (h0 : Valid l d) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.431) :
    scaledSlope l d b m t ∈ Icc (-1:ℝ) 0.431 ∧
      curvature l d b m t ∈ Icc (0:ℝ) (Q (scaledSlope l d b m t)) := by
  have hp := add_pos_of_pos_of_nonneg hl ht
  have hq := div_pos hl hp
  have hq' := (div_le_one hp).mpr (le_add_of_nonneg_right ht)
  have hs := JointEntropy.Comp.axis_mono hl h0 hb ht hv
  apply scaled_bounds ⟨hq.le,hq'⟩ (sub_nonneg.mpr hs) _ hm
  have he : axis l d b t-tag l d ≤ Real.log ((l+t)/l) + Real.log 2 := by
    rw [Real.log_div hp.ne' hl.ne']
    unfold axis tag JointEntropy.Comp.axis JointEntropy.Comp.tag
    linarith only [(JointEntropy.Comp.Valid.ratio h0 hl).2,
      (JointEntropy.Comp.Valid.ratio hv hp).1]
  have he' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hq.le
  rw [Real.exp_add, Real.exp_log (div_pos hp hl), Real.exp_log (by norm_num : (0:ℝ)<2),
    ← mul_assoc, div_mul_div_cancel₀ hp.ne', div_self hl.ne', one_mul] at he'
  exact he'

private theorem decay_deriv (m z : ℝ) : HasDerivAt (decay 1 m) (-Q (decay 1 m z)) z := by
  have hd := (((((hasDerivAt_id' z).const_mul (1.58/3.125)).exp).const_mul
    (1-1.58*m)).const_sub 1).div_const 1.58
  convert hd using 1
  · rfl
  · unfold Q decay
    ring

private theorem model_deriv_aux {s : ℝ} (h : 0 < l+s)
    (hu : ratio l d b s ∈ Icc 0 (Real.log 2))
    (hq : HasDerivAt (ratio l d b) ((b-ratio l d b s)/(l+s)) s)
    (hr : HasDerivAt (axis l d b) ((1+ratio l d b s-b)/(l+s)) s) :
    HasDerivAt (model l d a b m) (modelDerivative l d a b m s) s := by
  have hw : HasDerivAt (fun z => l/(l+z)) (-(l/(l+s))/(l+s)) s := by
    convert (hasDerivAt_const s l).div ((hasDerivAt_id' s).const_add l) h.ne' using 1
    field_simp
    ring
  have hslope : HasDerivAt (scaledSlope l d b m)
      ((-scaledSlope l d b m s - curvature l d b m s*(1+ratio l d b s-b))/(l+s)) s := by
    convert hw.mul ((decay_deriv m (axis l d b s-tag l d)).comp s
      (hr.sub_const (tag l d))) using 1
    · rfl
    unfold scaledSlope curvature
    simp only [Function.comp_apply]
    ring
  have hx := (hq.const_add 1).sub_const a
  have he := (edge_deriv hu a).comp s hq
  convert (hr.add (hx.mul (hslope.const_add 1))).add he using 1
  · rfl
  dsimp only [modelDerivative]
  ring

/-- The model is increasing across the whole admissible affine segment,
including possible saturation of either displacement bound. -/
theorem model_monotoneOn (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.431) :
    MonotoneOn (model l d a b m) (Icc 0 t) := by
  have hder (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivAt (model l d a b m) (modelDerivative l d a b m s) s := by
    have h := add_pos_of_pos_of_nonneg hl hs.1
    have hv' := JointEntropy.Comp.Valid.mix h0 hv hs
    exact model_deriv_aux h (hv'.ratio h)
      (JointEntropy.Comp.ratio_deriv h) (JointEntropy.Comp.axis_deriv h)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := modelDerivative l d a b m)
    (convex_Icc 0 t) (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) t := interior_subset hs
  have hv' := JointEntropy.Comp.Valid.mix h0 hv hs'
  have h := add_pos_of_pos_of_nonneg hl hs'.1
  have hu : ratio l d b s ∈ Icc 0 (Real.log 2) := hv'.ratio h
  obtain ⟨hscale, hcoef⟩ := model_bounds hl h0 hb hs'.1 hv' hm
  exact div_nonneg (sub_nonneg.mpr (mixed_model hu hscale hcoef ha hb)) h.le

theorem model_mono (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.431) :
    model l d a b m 0 ≤ model l d a b m t :=
  model_monotoneOn hl h0 ha hb hv hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

end JointEntropy.Ten.Comp
