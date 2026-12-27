import JointEntropy.HexChord
import JointEntropy.MidIrregular

/-! Six-normal §4. Combine the two endpoint estimates with the
three-prefix bound for an arbitrary measurable normal section. -/
namespace JointEntropy.Hex
open Set MeasureTheory

variable {p a b u w x t : ℝ}

/-- Keep the lower bound on the affine slope as well as both bounds
on the intercept. Equal endpoints are allowed. -/
private theorem chord_data (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ 0.157*(1-u)) (hw' : 0.157*(1-w) ≤ Real.log 2*w) :
    ∃ a b : ℝ, -0.157 ≤ a ∧ 0 ≤ b ∧ b ≤ 0.157 ∧ b ≤ 0.86*u ∧
      a*u+b = Real.log 2*u ∧ a*w+b = 0.157*(1-w) := by
  rcases huw.eq_or_lt with rfl | h
  · exact ⟨Real.log 2, 0, by linarith only [Real.log_two_gt_d9], le_rfl, by norm_num,
      mul_nonneg (by norm_num) hu.1, add_zero _, (add_zero _).trans (le_antisymm hu' hw')⟩
  let a := (0.157*(1-w)-Real.log 2*u)/(w-u)
  let b := Real.log 2*u-a*u
  have hpos := sub_pos.mpr h
  have hmul : a*(w-u) = 0.157*(1-w)-Real.log 2*u := div_mul_cancel₀ _ hpos.ne'
  have ha : -0.157 ≤ a := (le_div_iff₀ hpos).mpr (by linarith only [hu'])
  have ha' : a ≤ Real.log 2 := (div_le_iff₀ hpos).mpr (by linarith only [hw'])
  have hleft : a*u+b = Real.log 2*u := by unfold b; ring
  have hright : a*w+b = 0.157*(1-w) := by linarith only [hmul, hleft]
  refine ⟨a, b, ha, sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha' hu.1),
    ?_, ?_, hleft, hright⟩
  · linarith only [hright, mul_le_mul_of_nonneg_right ha hw.1]
  · have hbound : Real.log 2-a ≤ 0.86 := by linarith only [ha, Real.log_two_lt_d9]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right hbound hu.1]

private theorem irregular_line_affine (a b x : ℝ) :
    irregularLine sixNegative x (a*x+b) = irregularCost sixNegative a b x := by
  by_cases hx : x = 0
  · simp [irregularLine, hx]
  have he : -Real.log (x * Real.exp (-(a*x+b)/x)) = irregularXi a b x := by
    rw [Real.log_mul hx (Real.exp_pos _).ne', Real.log_exp, irregularXi, neg_div,
      add_div, mul_div_cancel_right₀ _ hx]
    ring
  simp only [irregularLine, he, irregularCost]

section
variable (hend : ∀ v ∈ Ioc (0:ℝ) 1, heightFactor p v ≤
    (-Real.log v + min (Real.log 2) (0.157*(1-v)/v)) +
      sixNegative (-Real.log v + min (Real.log 2) (0.157*(1-v)/v)))
include hend

private theorem endpoint (hx : x ∈ Icc (0:ℝ) 1)
    (he : a*x+b = Real.log 2*x ∨ a*x+b = 0.157*(1-x)) :
    kernel p x ≤ irregularCost sixNegative a b x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0, kernel]
  have ht : -Real.log x + min (Real.log 2) (0.157*(1-x)/x) ≤ irregularXi a b x := by
    rw [irregularXi, add_assoc, ← mul_div_cancel_right₀ a h0.ne', ← add_div]
    rcases he with h | h
    · rw [h, mul_div_cancel_right₀ _ h0.ne']
      exact add_le_add le_rfl (min_le_left _ _)
    · rw [h]
      exact add_le_add le_rfl (min_le_right _ _)
  have hk : x * heightFactor p x = kernel p x := by
    unfold heightFactor kernel
    field_simp
  rw [← hk, irregularCost]
  exact mul_le_mul_of_nonneg_left ((hend x ⟨h0, hx.2⟩).trans
    (add_le_add ht (sixNegative_mono ht))) h0.le

/-- At u = 0 the intercept vanishes and monotonicity suffices. -/
theorem fee_chord (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ 0.157*(1-u)) (hw' : 0.157*(1-w) ≤ Real.log 2*w) :
    (1-t)*kernel p u + t*kernel p w ≤
      irregularLine sixNegative ((1-t)*u+t*w) ((1-t)*(Real.log 2*u)+t*(0.157*(1-w))) := by
  obtain ⟨a,b,ha,hb,hb',hbu,hleft,hright⟩ := chord_data hu hw huw hu' hw'
  rw [← hleft, ← hright, show (1-t)*(a*u+b)+t*(a*w+b) = a*((1-t)*u+t*w)+b by ring,
    irregular_line_affine]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (endpoint hend hu (Or.inl hleft)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (endpoint hend hw (Or.inr hright)) ht.1)) ?_
  rcases hu.1.eq_or_lt with h0 | h0
  · have hb0 : b = 0 := by linarith only [hbu, h0, hb]
    simpa [← h0, hb0] using irregular_chord_zero sixNegative_mono a hw.1 ht
  exact (chord_concave (w := w) h0 ha hb hb' hbu).2
    (left_mem_Icc.mpr huw) (right_mem_Icc.mpr huw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end

/-- Endpoint comparison implies the full irregular-line bound at d = 0.157. -/
theorem irregular (hp : 1 < p)
    (hend : ∀ v ∈ Ioc (0:ℝ) 1, heightFactor p v ≤
      (-Real.log v + min (Real.log 2) (0.157*(1-v)/v)) +
        sixNegative (-Real.log v + min (Real.log 2) (0.157*(1-v)/v)))
    {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      irregularLine sixNegative (volume.real A) (minFee A (Real.log 2) 0.157) := by
  obtain ⟨t,u,w,ht,hu,hw,huw,hu',hw',hv,hδ,hP⟩ :=
    minFee_chord hp hA hs (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by norm_num : (0:ℝ) ≤ 0.157)
  rw [hv, hδ]
  exact hP.trans (fee_chord hend ht hu hw huw hu' hw')

end JointEntropy.Hex
