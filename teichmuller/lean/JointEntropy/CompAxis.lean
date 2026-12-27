import JointEntropy.CompPaths

/-! Elementary geometry of an affine prefix-cost path. At positive
length the tag increases with the step, while its normalized shift
is at most one. -/
noncomputable section
open Set
namespace JointEntropy.Comp

theorem Valid.ratio {l d : ℝ} (h : Valid l d) (hl : 0 < l) :
    d/l ∈ Icc (0:ℝ) (Real.log 2) :=
  ⟨div_nonneg h.1 hl.le, (div_le_iff₀ hl).mpr h.2⟩

/-- Feasibility of both endpoints controls the whole segment. -/
theorem Valid.mix {l d b t s : ℝ} (h0 : Valid l d)
    (ht : Valid (l+t) (d+b*t)) (hs : s ∈ Icc (0:ℝ) t) :
    Valid (l+s) (d+b*s) := by
  rcases (hs.1.trans hs.2).eq_or_lt with he | hp
  · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq he.symm) hs.1
    simpa [hs0] using h0
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [mul_nonneg h0.1 (sub_nonneg.mpr hs.2), mul_nonneg ht.1 hs.1]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right h0.2 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_right ht.2 hs.1]

variable {l d b t m : ℝ}

theorem ratio_deriv (h : 0 < l+t) :
    HasDerivAt (ratio l d b) ((b-ratio l d b t)/(l+t)) t := by
  have hd := (((hasDerivAt_id' t).const_mul b).const_add d).div
    ((hasDerivAt_id' t).const_add l) h.ne'
  unfold ratio
  convert hd using 1
  field_simp

theorem axis_deriv (h : 0 < l+t) :
    HasDerivAt (axis l d b) ((1+ratio l d b t-b)/(l+t)) t := by
  have hd := (((hasDerivAt_id' t).const_add l).log h.ne').sub
    (ratio_deriv (d := d) (b := b) h)
  convert hd using 1
  · rfl
  · ring

theorem axis_deriv_pos (h : 0 < l+t) (hv : Valid (l+t) (d+b*t)) (hb : Step b) :
    0 < (1+ratio l d b t-b)/(l+t) := by
  apply div_pos _ h
  unfold ratio
  linarith only [(hv.ratio h).1, hb.2, Real.log_two_lt_d9]

theorem axis_mono (hl : 0 < l) (h0 : Valid l d) (hb : Step b)
    (ht : 0 ≤ t) (_hv : Valid (l+t) (d+b*t)) :
    tag l d ≤ axis l d b t := by
  have hp := add_pos_of_pos_of_nonneg hl ht
  have hlog := Real.log_le_sub_one_of_pos (div_pos hl hp)
  rw [Real.log_div hl.ne' hp.ne'] at hlog
  have hbt : b*t ≤ t :=
    mul_le_of_le_one_left ht (by linarith only [hb.2, Real.log_two_lt_d9])
  have hfrac : (d+b*t)/(l+t) ≤ d/l + (1-l/(l+t)) := by
    rw [add_div, show 1-l/(l+t) = t/(l+t) by field_simp; ring]
    exact add_le_add (div_le_div_of_nonneg_left h0.1 hl (le_add_of_nonneg_right ht))
      (div_le_div_of_nonneg_right hbt hp.le)
  unfold axis tag
  linarith only [hfrac, hlog]

theorem axis_scale_bounds (hl : 0 < l) (h0 : Valid l d) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.377) :
    l/(l+t)*(m-0.153*(axis l d b t-tag l d)) ∈ Icc (-0.30:ℝ) 0.377 := by
  have hp := add_pos_of_pos_of_nonneg hl ht
  have hq := div_pos hl hp
  have hq' := (div_le_one hp).mpr (le_add_of_nonneg_right ht)
  have hshift : axis l d b t - tag l d ≤ (l+t)/l := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp hl)
    rw [Real.log_div hp.ne' hl.ne'] at hlog
    unfold axis tag
    linarith only [hlog, (h0.ratio hl).2, (hv.ratio hp).1, Real.log_two_lt_d9]
  constructor
  · have hc := mul_le_mul_of_nonneg_left hshift hq.le
    rw [div_mul_div_cancel₀ hp.ne', div_self hl.ne'] at hc
    linarith only [hc, mul_nonneg hq.le hm.1]
  · have hc := mul_le_mul_of_nonneg_left (axis_mono hl h0 hb ht hv) hq.le
    linarith only [hc, mul_le_of_le_one_left hm.1 hq', hm.2]

end JointEntropy.Comp

