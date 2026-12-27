import JointEntropy.TenTariff
import JointEntropy.TenRate
import JointEntropy.TenGrowth

/-!
# Irregular normal lines in dimension ten (ten-normal.md §5)

Use the supporting slope of B at the smaller argument. On each side of
ξ=1 the first derivative of the perspective is antitone by a finite
difference comparison. Joining the estimates at ξ=1 does not require
the rate to be differentiable at any of its switches.
-/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten

variable {q p a b x y u w t : ℝ}

private def lineSlope (q a b x : ℝ) :=
  let ξ := irregularXi a b x
  ξ + B q ξ - (1+b/x)*(1+rate q ξ)

private theorem xi_deriv (a b : ℝ) (hx : 0 < x) :
    HasDerivAt (irregularXi a b) (-(1+b/x)/x) x := by
  have h := (((Real.hasDerivAt_log hx.ne').neg).add_const a).add
    ((hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne')
  convert h using 1
  · rfl
  · field_simp
    ring

private theorem line_deriv (hq : admissible q) (a b : ℝ) (hx : 0 < x) :
    HasDerivAt (irregularCost (B q) a b) (lineSlope q a b x) x := by
  have h := xi_deriv a b hx
  have h' := (B_deriv hq (irregularXi a b x)).comp x h
  convert (hasDerivAt_id' x).mul (h.add h') using 1
  · rfl
  · simp only [lineSlope, Pi.add_apply, Function.comp_apply]
    field_simp
    ring

private theorem Q_nonneg (hq : admissible q) (z : ℝ) : 0 ≤ Q (rate q z) := by
  unfold Q
  exact div_nonneg (by linarith only [(rate_mem hq z).2, hq.2]) (by norm_num)

/-- In logarithmic coordinates the change in b/x is at most b/x times
the positive logarithmic increment. -/
private theorem xi_increment (a : ℝ) (hb : 0 ≤ b) (hx : 0 < x) (hxy : x ≤ y) :
    irregularXi a b y ≤ irregularXi a b x ∧
    irregularXi a b x - irregularXi a b y ≤ (1+b/x)*(Real.log y-Real.log x) := by
  have hy := hx.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have he : b/x*(x/y) = b/y := by field_simp
  unfold irregularXi
  constructor
  · linarith only [Real.log_le_log hx hxy, div_le_div_of_nonneg_left hb hx hxy]
  · linarith only [he, mul_le_mul_of_nonneg_left hlog (div_nonneg hb hx.le)]

/-- A two-point estimate: the ratio is taken at the smaller x, the
curvature at the smaller argument ξ(y). -/
private theorem slope_step (hq : admissible q) (hb : 0 ≤ b) (hx : 0 < x) (hxy : x ≤ y)
    (hcurv : (1+b/x)^2*Q (rate q (irregularXi a b y)) ≤ 1) :
    lineSlope q a b y ≤ lineSlope q a b x := by
  let X := irregularXi a b x
  let Y := irregularXi a b y
  let L := Real.log y - Real.log x
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have hR : 0 ≤ 1+b/x := by positivity
  have hξ := xi_increment a hb hx hxy
  have hD : (1+b/x)*(rate q X - rate q Y) ≤ L := by
    calc
      _ ≤ (1+b/x)*(Q (rate q Y)*((1+b/x)*L)) :=
        mul_le_mul_of_nonneg_left
          ((rate_growth hq hξ.1).trans (mul_le_mul_of_nonneg_left hξ.2 (Q_nonneg hq Y))) hR
      _ = (1+b/x)^2*Q (rate q Y)*L := by ring
      _ ≤ L := mul_le_of_le_one_left hL hcurv
  have he : X-Y = L + (b/x-b/y) := by unfold X Y L irregularXi; ring
  have he' := congrArg (fun z => rate q Y * z) he
  change Y+B q Y - (1+b/y)*(1+rate q Y) ≤ X+B q X - (1+b/x)*(1+rate q X)
  linarith only [he, he', hD, B_support hq Y X, mul_nonneg (rate_mem hq Y).1 hL]

private lemma small_step (hq : admissible q) (hb : 0 ≤ b) (hb' : b ≤ 0.173)
    (hx : 0 < x) (hxy : x ≤ y) (hfee : 0 ≤ a*x+b) (h : irregularXi a b x ≤ 1) :
    lineSlope q a b y ≤ lineSlope q a b x := by
  have ha : 0 ≤ a+b/x := by
    have ho := div_nonneg hfee hx.le
    rwa [add_div, mul_div_cancel_right₀ _ hx.ne'] at ho
  have hlog : Real.log x⁻¹ ≤ 1 := by
    rw [Real.log_inv]
    unfold irregularXi at h
    linarith only [ha, h]
  have hinv : x⁻¹ ≤ 3 := ((Real.log_le_iff_le_exp (inv_pos.mpr hx)).mp hlog).trans
    (by linarith only [Real.exp_one_lt_d9])
  have hs : 1+b/x ≤ 1.519 := by
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul hb' hinv (inv_nonneg.mpr hx.le) (by norm_num)]
  have hQ : Q (rate q (irregularXi a b y)) ≤ 0.32 := by
    rw [Q, div_le_iff₀ (by norm_num : (0:ℝ) < 3.125)]
    linarith only [(rate_mem hq (irregularXi a b y)).1]
  exact slope_step hq hb hx hxy
    ((mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hQ
      (Q_nonneg hq _) (sq_nonneg _)).trans (by norm_num))

private lemma large_step (hq : admissible q) (hT : T q ≤ 0.600) (hb : 0 ≤ b)
    (hx : 0 < x) (hxy : x ≤ y) (hbx : b ≤ 0.867*x) (h : 1 ≤ irregularXi a b y) :
    lineSlope q a b y ≤ lineSlope q a b x := by
  have hs : 1+b/x ≤ 1.867 := by linarith only [(div_le_iff₀ hx).mpr hbx]
  have hQ : Q (rate q (irregularXi a b y)) ≤ 0.27 := by
    rw [Q, div_le_iff₀ (by norm_num : (0:ℝ) < 3.125)]
    linarith only [rate_large hq hT h]
  exact slope_step hq hb hx hxy
    ((mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hQ
      (Q_nonneg hq _) (sq_nonneg _)).trans (by norm_num))

/-- The two curvature estimates need only hold on their own ranges. When
the arguments straddle 1, split at an actual crossing of ξ=1. -/
private theorem chord_concave (hq : admissible q) (hT : T q ≤ 0.600) (hu : 0 < u)
    (hb : 0 ≤ b) (hb' : b ≤ 0.173) (hbu : b ≤ 0.867*u)
    (hfee : ∀ x ∈ Icc u w, 0 ≤ a*x+b) :
    ConcaveOn ℝ (Icc u w) (irregularCost (B q) a b) := by
  have hd (x : ℝ) (hx : x ∈ Icc u w) := line_deriv hq a b (hu.trans_le hx.1)
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [(hd _ hx').deriv, (hd _ hy').deriv]
  have hx0 := hu.trans_le hx'.1
  have hbx : b ≤ 0.867*x := by linarith only [hbu, hx'.1]
  rcases le_total (irregularXi a b x) 1 with h | h
  · exact small_step hq hb hb' hx0 hxy (hfee _ hx') h
  rcases le_total 1 (irregularXi a b y) with h' | h'
  · exact large_step hq hT hb hx0 hxy hbx h'
  have hc : ContinuousOn (irregularXi a b) (Icc x y) :=
    fun z hz => (xi_deriv a b (hx0.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy hc (show 1 ∈ Icc _ _ from ⟨h', h⟩)
  have hz' := Icc_subset_Icc hx'.1 hy'.2 hz
  exact (small_step hq hb hb' (hx0.trans_le hz.1) hz.2 (hfee _ hz') he.le).trans
    (large_step hq hT hb hx0 hz.1 hbx he.ge)

/-- The affine fee through the two endpoint costs has a nonnegative
intercept, bounded both absolutely and relative to its left endpoint. -/
private theorem chord_data (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ 0.173*(1-u)) (hw' : 0.173*(1-w) ≤ Real.log 2*w) :
    ∃ a b : ℝ, 0 ≤ b ∧ b ≤ 0.173 ∧ b ≤ 0.867*u ∧
      a*u+b = Real.log 2*u ∧ a*w+b = 0.173*(1-w) ∧
      ∀ x ∈ Icc u w, 0 ≤ a*x+b := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases huw.eq_or_lt with rfl | h
  · refine ⟨Real.log 2, 0, le_rfl, by norm_num, mul_nonneg (by norm_num) hu.1,
      add_zero _, (add_zero _).trans (le_antisymm hu' hw'), fun x hx => ?_⟩
    exact add_nonneg (mul_nonneg hc.le (hu.1.trans hx.1)) le_rfl
  let a := (0.173*(1-w)-Real.log 2*u)/(w-u)
  let b := Real.log 2*u-a*u
  have hpos := sub_pos.mpr h
  have hmul : a*(w-u) = 0.173*(1-w)-Real.log 2*u := div_mul_cancel₀ _ hpos.ne'
  have ha : -0.173 ≤ a := (le_div_iff₀ hpos).mpr (by linarith only [hu'])
  have ha' : a ≤ Real.log 2 := (div_le_iff₀ hpos).mpr (by linarith only [hw'])
  have hleft : a*u+b = Real.log 2*u := by unfold b; ring
  have hright : a*w+b = 0.173*(1-w) := by linarith only [hmul, hleft]
  refine ⟨a, b, sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha' hu.1),
    ?_, ?_, hleft, hright, ?_⟩
  · linarith only [hright, mul_le_mul_of_nonneg_right ha hw.1]
  · have hbound : Real.log 2-a ≤ 0.867 := by linarith only [ha, Real.log_two_lt_d9]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right hbound hu.1]
  · intro x hx
    rcases le_total 0 a with h0 | h0
    · linarith only [hleft, mul_nonneg hc.le hu.1, mul_le_mul_of_nonneg_left hx.1 h0]
    · linarith only [hright, hw.2, mul_le_mul_of_nonpos_left hx.2 h0]

private theorem endpoint (hg : governs q p) (hx : x ∈ Icc (0:ℝ) 1)
    (he : a*x+b = Real.log 2*x ∨ a*x+b = 0.173*(1-x)) :
    kernel p x ≤ irregularCost (B q) a b x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · simp [← h0, kernel]
  have ht : terminalTime x ≤ irregularXi a b x := by
    rw [terminalTime, irregularXi, add_assoc, ← mul_div_cancel_right₀ a h0.ne',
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
    (add_le_add ht (B_mono hg.1 ht))) h0.le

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
theorem fee_chord (hg : governs q p) (hT : T q ≤ 0.600)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (huw : u ≤ w)
    (hu' : Real.log 2*u ≤ 0.173*(1-u)) (hw' : 0.173*(1-w) ≤ Real.log 2*w) :
    (1-t)*kernel p u + t*kernel p w ≤
      irregularLine (B q) ((1-t)*u+t*w) ((1-t)*(Real.log 2*u)+t*(0.173*(1-w))) := by
  obtain ⟨a,b,hb,hb',hbu,hleft,hright,hfee⟩ := chord_data hu hw huw hu' hw'
  rw [← hleft, ← hright, show (1-t)*(a*u+b)+t*(a*w+b) = a*((1-t)*u+t*w)+b by ring,
    irregular_line_affine]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (endpoint hg hu (Or.inl hleft)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (endpoint hg hw (Or.inr hright)) ht.1)) ?_
  rcases hu.1.eq_or_lt with h0 | h0
  · have hb0 : b = 0 := by linarith only [hbu, h0, hb]
    simpa [← h0, hb0] using irregular_chord_zero (B_mono hg.1) a hw.1 ht
  exact (chord_concave hg.1 hT h0 hb hb' hbu hfee).2
    (left_mem_Icc.mpr huw) (right_mem_Icc.mpr huw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- ten-normal.md §5 for arbitrary measurable lines. Both the empty and
full line are covered. The displacement uses the original physical units. -/
theorem irregular (hg : governs q p) (ht : T q ∈ Icc (0.599:ℝ) 0.600) (hp : 1 < p)
    {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      volume.real A * Grid.unitCost (B q) A := by
  obtain ⟨t,u,w,ht',hu,hw,huw,hu',hw',hv,hδ,hP⟩ :=
    minFee_chord hp hA hs (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by norm_num : (0:ℝ) ≤ 0.173)
  refine (hP.trans (fee_chord hg ht.2 ht' hu hw huw hu' hw')).trans_eq ?_
  rw [← hv, ← hδ, minFee_eq_height hs]
  rfl

end JointEntropy.Ten
end
