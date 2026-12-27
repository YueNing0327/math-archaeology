import JointEntropy.BudgetDefs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp

/-!
The two nonconstant branches of seven-next §3.1.  Jensen's inequality for log
turns the derivative sign at a candidate maximizer into a comparison on the
entire interval.  In particular, no value of log at b = 0 is used.
-/

noncomputable section
namespace JointEntropy

def logBranch (F a D g L b : ℝ) :=
  demand F a (D*b + (1-b)*g) + 2*L*Real.log b

def peak (F a D g L l r : ℝ) :=
  if D ≤ g then r else max l (min r (2*L*(a+g) / ((F*(1+a)-2*L)*(D-g))))

variable {F a D g L b l r : ℝ}

/-- In the weighted geometric-mean bound take the two inputs 1 and b/y,
with weights 1-t/w and t/w. -/
private theorem ratio_bound {w t X Y y : ℝ} (hw : 0 < w) (ht : 0 < t) (htw : t < w)
    (hb : 0 < b) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (hcmp : ((w-t)*y + t*b) * Y ≤ w*y*X) :
    t*(Real.log b - Real.log y) ≤ w*(Real.log X - Real.log Y) := by
  have hwt : 0 < t/w := div_pos ht hw
  have hμ : 0 < 1-t/w := sub_pos.mpr ((div_lt_one hw).mpr htw)
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1))
    (show b/y ∈ Set.Ioi 0 from div_pos hb hy) hμ.le hwt.le (sub_add_cancel 1 (t/w))
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hj
  have hrat : 1 - t/w + t/w*(b/y) ≤ X/Y := by
    field_simp
    linarith only [hcmp]
  have h := hj.trans (Real.log_le_log (add_pos hμ (mul_pos hwt (div_pos hb hy))) hrat)
  rw [Real.log_div hb.ne' hy.ne', Real.log_div hX.ne' hY.ne'] at h
  calc
    _ = w * (t/w * (Real.log b - Real.log y)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hw.le

/-- The affine factor in hsign is the numerator of the log-branch derivative
at y. The denominator there is positive. -/
private theorem logBranch_compare {y : ℝ}
    (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hL : 0 < L) (hw : 2*L < F*(1+a))
    (hb : 0 < b) (hb1 : b ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hsign : (b-y)*(2*L*(a+g) - (F*(1+a)-2*L)*(D-g)*y) ≤ 0) :
    logBranch F a D g L b ≤ logBranch F a D g L y := by
  have hden {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 < a + (D*x + (1-x)*g) :=
    add_pos_of_pos_of_nonneg ha
      (add_nonneg (mul_nonneg hD hx.le) (mul_nonneg (sub_nonneg.mpr hx1) hg))
  have hde := hden hb hb1
  have hdy := hden hy hy1
  have hu : 0 < 1+a := by positivity
  have hr := ratio_bound (mul_pos (zero_lt_one.trans_le hF) hu)
    (mul_pos (by norm_num : (0:ℝ) < 2) hL) hw hb hy hde hdy (by linarith only [hsign])
  unfold logBranch demand
  rw [Real.log_div hu.ne' hde.ne', Real.log_div hu.ne' hdy.ne']
  linarith only [hr]

/-- If the derivative numerator at the right endpoint is nonnegative, that
endpoint suffices. No lower endpoint strictly greater than zero is required. -/
theorem logBranch_right (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hL : 0 < L) (hw : 2*L < F*(1+a)) (hb0 : 0 < b) (hbr : b ≤ r) (hr : r ≤ 1)
    (hsign : 0 ≤ 2*L*(a+g) - (F*(1+a)-2*L)*(D-g)*r) :
    logBranch F a D g L b ≤ logBranch F a D g L r :=
  logBranch_compare hF ha hD hg hL hw hb0 (hbr.trans hr) (hb0.trans_le hbr) hr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbr) hsign)

/-- Clipping a positive zero of the derivative numerator keeps the candidate
strictly positive, even on an interval starting at 0. -/
private theorem clip_sign {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hb : b ∈ Set.Icc l r) (hb0 : 0 < b) :
    let y := max l (min r (u/v))
    0 < y ∧ y ≤ r ∧ (b-y)*(u-v*y) ≤ 0 := by
  intro y
  refine ⟨lt_max_of_lt_right (lt_min (hb0.trans_le hb.2) (div_pos hu hv)),
    max_le (hb.1.trans hb.2) (min_le_left _ _), ?_⟩
  unfold y
  rcases le_total r (u/v) with h | h
  · rw [min_eq_left h, max_eq_right (hb.1.trans hb.2)]
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.2)
    rw [mul_comm]
    exact sub_nonneg.mpr ((le_div_iff₀ hv).mp h)
  rw [min_eq_right h]
  rcases le_total (u/v) l with h' | h'
  · rw [max_eq_left h']
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.1)
    rw [mul_comm]
    exact sub_nonpos.mpr ((div_le_iff₀ hv).mp h')
  rw [max_eq_right h', mul_div_cancel₀ _ hv.ne', sub_self, mul_zero]

/-- Seven-next §3.1: evaluate once at the stationary point clipped to [l,r],
or at the right endpoint if the denominator is nonincreasing. -/
theorem logBranch_peak (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hL : 0 < L) (hw : 2*L < F*(1+a)) (hl : 0 ≤ l)
    (hb : b ∈ Set.Icc l r) (hb0 : 0 < b) (hr : r ≤ 1) :
    logBranch F a D g L b ≤ logBranch F a D g L (peak F a D g L l r) := by
  unfold peak
  split
  next h =>
    refine logBranch_right hF ha hD hg hL hw hb0 hb.2 hr ?_
    apply sub_nonneg.mpr
    apply le_trans (b := 0) _ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.le) (sub_nonpos.mpr h))
      (hl.trans (hb.1.trans hb.2))
  next h =>
    obtain ⟨hy, hyr, hsign⟩ := clip_sign
      (by positivity : 0 < 2*L*(a+g))
      (mul_pos (sub_pos.mpr hw) (sub_pos.mpr (lt_of_not_ge h))) hb hb0
    exact logBranch_compare hF ha hD hg hL hw hb0 (hb.2.trans hr) hy (hyr.trans hr) hsign

/-- Subtracting an affine price preserves convexity of demand, so the two
endpoints control the whole branch. -/
theorem affine_branch {K : ℝ} (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D)
    (hl : 0 ≤ l) (hb : b ∈ Set.Icc l r) :
    demand F a (D*b) - K*(1-b) ≤
      max (demand F a (D*l) - K*(1-l)) (demand F a (D*r) - K*(1-r)) := by
  have hc : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x => demand F a (D*x) - K*(1-x)) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy s t hs ht hst
    have hu : 0 < 1+a := by positivity
    have hw := mul_pos (zero_lt_one.trans_le hF) hu
    have hd {z : ℝ} (hz : 0 ≤ z) := add_pos_of_pos_of_nonneg ha (mul_nonneg hD hz)
    have hxy := hd (add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy))
    have hj := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (hd hx)) (Set.mem_Ioi.mpr (hd hy)) hs ht hst
    simp only [smul_eq_mul, demand] at hj ⊢
    have heq : s*(a+D*x)+t*(a+D*y) = a+D*(s*x+t*y) := by
      linarith only [congrArg (fun z => z*a) hst]
    rw [heq] at hj
    rw [Real.log_div hu.ne' hxy.ne', Real.log_div hu.ne' (hd hx).ne',
      Real.log_div hu.ne' (hd hy).ne']
    have hconst := congrArg (fun z => z*(F*(1+a)*Real.log (1+a)-K)) hst
    linarith only [mul_le_mul_of_nonneg_left hj hw.le, hconst]
  exact hc.le_max_of_mem_Icc hl (hl.trans (hb.1.trans hb.2)) hb

end JointEntropy
end
