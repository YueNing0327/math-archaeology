import JointEntropy.SeptChord
import JointEntropy.MidIrregular

/-! Seven-normal §5: apply the actual prefix decomposition to the
two endpoint proportions. The zero-width endpoint is handled separately. -/
namespace JointEntropy.Sept
open Set MeasureTheory

variable {q p a b u w x t : ℝ}

/-- The affine fee through the two endpoint costs has a nonnegative
intercept, bounded both absolutely and relative to its left endpoint. -/
private theorem chord_data (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ (1/6)*(1-u)) (hw' : (1/6)*(1-w) ≤ Real.log 2*w) :
    ∃ a b : ℝ, 0 ≤ b ∧ b ≤ (1/6) ∧ b ≤ 0.86*u ∧
      a*u+b = Real.log 2*u ∧ a*w+b = (1/6)*(1-w) ∧
      ∀ x ∈ Icc u w, 0 ≤ a*x+b := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases huw.eq_or_lt with rfl | h
  · refine ⟨Real.log 2, 0, le_rfl, by norm_num, mul_nonneg (by norm_num) hu.1,
      add_zero _, (add_zero _).trans (le_antisymm hu' hw'), fun x hx => ?_⟩
    exact add_nonneg (mul_nonneg hc.le (hu.1.trans hx.1)) le_rfl
  let a := ((1/6)*(1-w)-Real.log 2*u)/(w-u)
  let b := Real.log 2*u-a*u
  have hpos := sub_pos.mpr h
  have hmul : a*(w-u) = (1/6)*(1-w)-Real.log 2*u := div_mul_cancel₀ _ hpos.ne'
  have ha : -(1/6) ≤ a := (le_div_iff₀ hpos).mpr (by linarith only [hu'])
  have ha' : a ≤ Real.log 2 := (div_le_iff₀ hpos).mpr (by linarith only [hw'])
  have hleft : a*u+b = Real.log 2*u := by unfold b; ring
  have hright : a*w+b = (1/6)*(1-w) := by linarith only [hmul, hleft]
  refine ⟨a, b, sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha' hu.1),
    ?_, ?_, hleft, hright, ?_⟩
  · linarith only [hright, mul_le_mul_of_nonneg_right ha hw.1]
  · have hbound : Real.log 2-a ≤ 0.86 := by linarith only [ha, Real.log_two_lt_d9]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right hbound hu.1]
  · intro x hx
    rcases le_total 0 a with h0 | h0
    · linarith only [hleft, mul_nonneg hc.le hu.1, mul_le_mul_of_nonneg_left hx.1 h0]
    · linarith only [hright, hw.2, mul_le_mul_of_nonpos_left hx.2 h0]

private theorem endpoint (hg : governs q p) (hx : x ∈ Icc (0:ℝ) 1)
    (he : a*x+b = Real.log 2*x ∨ a*x+b = (1/6)*(1-x)) :
    kernel p x ≤ irregularCost (B q) a b x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0, kernel]
  have ht : time x ≤ irregularXi a b x := by
    rw [time, irregularXi, add_assoc, ← mul_div_cancel_right₀ a h0.ne',
      ← add_div]
    rcases he with h | h
    · rw [h, mul_div_cancel_right₀ _ h0.ne']
      exact add_le_add le_rfl (min_le_left _ _)
    · rw [h]
      exact add_le_add le_rfl (min_le_right _ _)
  have hk : x * heightFactor p x = kernel p x := by
    unfold heightFactor kernel
    field_simp
  rw [← hk, irregularCost]
  exact mul_le_mul_of_nonneg_left ((hg.2 x ⟨h0, hx.2⟩).trans
    (add_le_add ht (Low.B_mono (tariff hg.1) ht))) h0.le

private theorem irregular_line_affine (q a b x : ℝ) :
    irregularLine (B q) x (a*x+b) = irregularCost (B q) a b x := by
  by_cases hx : x = 0
  · simp [irregularLine, hx]
  have he : -Real.log (x * Real.exp (-(a*x+b)/x)) = irregularXi a b x := by
    rw [Real.log_mul hx (Real.exp_pos _).ne', Real.log_exp, irregularXi, neg_div,
      add_div, mul_div_cancel_right₀ _ hx]
    ring
  simp only [irregularLine, he, irregularCost]

/-- The positive branch uses two smooth comparisons. At u=0 the intercept
vanishes and monotonicity of the price suffices; no log limit is assumed. -/
theorem fee_chord (hg : governs q p)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ (1/6)*(1-u)) (hw' : (1/6)*(1-w) ≤ Real.log 2*w) :
    (1-t)*kernel p u + t*kernel p w ≤
      irregularLine (B q) ((1-t)*u+t*w) ((1-t)*(Real.log 2*u)+t*((1/6)*(1-w))) := by
  obtain ⟨a,b,hb,hb',hbu,hleft,hright,hfee⟩ := chord_data hu hw huw hu' hw'
  rw [← hleft, ← hright, show (1-t)*(a*u+b)+t*(a*w+b) = a*((1-t)*u+t*w)+b by ring,
    irregular_line_affine]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (endpoint hg hu (Or.inl hleft)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (endpoint hg hw (Or.inr hright)) ht.1)) ?_
  rcases hu.1.eq_or_lt with h0 | h0
  · have hb0 : b = 0 := by linarith only [hbu, h0, hb]
    simpa [← h0, hb0, tariff] using irregular_chord_zero (Low.B_mono (tariff hg.1)) a hw.1 ht
  exact (chord_concave hg.1 h0 hb hb' hbu hfee).2
    (left_mem_Icc.mpr huw) (right_mem_Icc.mpr huw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Arbitrary measurable normal lines; neither a regularity assumption
nor a bound on the number of components of A is needed. -/
theorem line_test (hg : governs q p) (hp : 1 < p) : Low.LineTest (tariff hg.1) p := by
  intro A hA hs
  obtain ⟨t,u,w,ht,hu,hw,huw,hu',hw',hv,hδ,hP⟩ :=
    minFee_chord hp hA hs (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by norm_num : (0:ℝ) ≤ 1/6)
  refine (hP.trans (fee_chord hg ht hu hw huw hu' hw')).trans_eq ?_
  rw [← hv, ← hδ, minFee_eq_height_of_nonneg hs (by norm_num : (0:ℝ) ≤ 1/6)]
  rfl

end JointEntropy.Sept
