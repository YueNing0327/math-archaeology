import JointEntropy.SeptTariff
import JointEntropy.IrregularChord
import JointEntropy.LowPrice

/-! Seven-normal §5: curvature of the cost along an affine displacement.
The growth bound 1/3.32 alone is too large to drop the slope of B.
The two-point inequality retains this slope at the lower argument,
including when either argument is on a clipping threshold. -/
noncomputable section
open Set
namespace JointEntropy.Sept

variable {q a b x y u w : ℝ}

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
  have h' := ((tariff hq).diff (irregularXi a b x)).comp x h
  convert (hasDerivAt_id' x).mul (h.add h') using 1
  · rfl
  · simp only [lineSlope, Pi.add_apply, Function.comp_apply, tariff]
    field_simp
    ring

private theorem clipped_growth (q : ℝ) (hxy : x ≤ y) :
    rate q y - rate q x ≤ (1/3.32)*(y-x) := by
  let f := fun t => (t-T q)/3.32
  have h := abs_min_sub_min_le_max q (max (f y) 0) q (max (f x) 0)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (max (f y) 0 - max (f x) 0))] at h
  have he : f y - f x = (1/3.32)*(y-x) := by unfold f; ring
  refine (le_abs_self _).trans (h.trans ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  rw [he, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy))]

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
    (hcurv : (1+b/x)^2*(1/3.32) ≤ 1+rate q (irregularXi a b y)) :
    lineSlope q a b y ≤ lineSlope q a b x := by
  let X := irregularXi a b x
  let Y := irregularXi a b y
  let L := Real.log y - Real.log x
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have hR : 0 ≤ 1+b/x := by positivity
  have hξ := xi_increment a hb hx hxy
  have hD : (1+b/x)*(rate q X - rate q Y) ≤ (1+rate q Y)*L := by
    calc
      _ ≤ (1+b/x)*((1/3.32)*((1+b/x)*L)) :=
        mul_le_mul_of_nonneg_left
          ((clipped_growth q hξ.1).trans (mul_le_mul_of_nonneg_left hξ.2 (by norm_num))) hR
      _ = (1+b/x)^2*(1/3.32)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcurv hL
  have he : X-Y = L + (b/x-b/y) := by unfold X Y L irregularXi; ring
  have he' := congrArg (fun z => rate q Y * z) he
  change Y+B q Y - (1+b/y)*(1+rate q Y) ≤ X+B q X - (1+b/x)*(1+rate q X)
  have hsup : rate q Y * (X-Y) ≤ B q X - B q Y := Low.B_support (tariff hq) Y X
  linarith only [he, he', hD, hsup]

private lemma small_step (hq : admissible q) (hb : 0 ≤ b) (hb' : b ≤ 1/6)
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
  have hs : 1+b/x ≤ 1.5 := by
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul hb' hinv (inv_nonneg.mpr hx.le) (by norm_num)]
  have hrate : 0 ≤ rate q (irregularXi a b y) := ((tariff hq).bound _).1
  exact slope_step hq hb hx hxy (by
    linarith only [hrate, pow_le_pow_left₀ (by positivity) hs 2])

private lemma large_step (hq : admissible q) (hb : 0 ≤ b)
    (hx : 0 < x) (hxy : x ≤ y) (hbx : b ≤ 0.86*x) (h : 1 ≤ irregularXi a b y) :
    lineSlope q a b y ≤ lineSlope q a b x := by
  have hs : 1+b/x ≤ 1.86 := by linarith only [(div_le_iff₀ hx).mpr hbx]
  have hrate : 0.2 < rate q (irregularXi a b y) := by
    have ht : T q ≤ 0.2845 := (T_bounds hq).2
    have he : 0.2 < (irregularXi a b y - T q) / 3.32 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3.32)]
      linarith only [h, ht]
    exact lt_min (by linarith only [hq.1]) (lt_max_of_lt_left he)
  exact slope_step hq hb hx hxy (by
    linarith only [hrate, pow_le_pow_left₀ (by positivity) hs 2])

/-- The two curvature estimates need only hold on their own ranges. When
the arguments straddle 1, split at an actual crossing of ξ=1. -/
theorem chord_concave (hq : admissible q) (hu : 0 < u)
    (hb : 0 ≤ b) (hb' : b ≤ 1/6) (hbu : b ≤ 0.86*u)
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
  have hbx : b ≤ 0.86*x := by linarith only [hbu, hx'.1]
  rcases le_total (irregularXi a b x) 1 with h | h
  · exact small_step hq hb hb' hx0 hxy (hfee _ hx') h
  rcases le_total 1 (irregularXi a b y) with h' | h'
  · exact large_step hq hb hx0 hxy hbx h'
  have hc : ContinuousOn (irregularXi a b) (Icc x y) :=
    fun z hz => (xi_deriv a b (hx0.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy hc (show 1 ∈ Icc _ _ from ⟨h', h⟩)
  have hz' := Icc_subset_Icc hx'.1 hy'.2 hz
  exact (small_step hq hb hb' (hx0.trans_le hz.1) hz.2 (hfee _ hz') he.le).trans
    (large_step hq hb hx0 hz.1 hbx he.ge)

end JointEntropy.Sept
