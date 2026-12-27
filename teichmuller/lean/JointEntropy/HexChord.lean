import Mathlib.Analysis.Complex.ExponentialBounds
import JointEntropy.HexSlope
import JointEntropy.IrregularChord

/-! Six-normal §4. The affine intercept controls the small-argument
curvature. On the exponential branch the finite differences of 1+B'
are compared on short subintervals of the argument, not on a fixed grid
in the original variable. No second derivative is needed at any join. -/
noncomputable section
open Set
namespace JointEntropy.Hex
variable {a b x y u w t : ℝ}

private def lineSlope (a b x : ℝ) :=
  let ξ := irregularXi a b x
  ξ + sixNegative ξ - (1+b/x)*(1+sixNegativeSlope ξ)

private theorem xi_deriv (a b : ℝ) (hx : 0 < x) :
    HasDerivAt (irregularXi a b) (-(1+b/x)/x) x := by
  have h := (((Real.hasDerivAt_log hx.ne').neg).add_const a).add
    ((hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne')
  convert h using 1
  · rfl
  · field_simp
    ring

private theorem line_deriv (a b : ℝ) (hx : 0 < x) :
    HasDerivAt (irregularCost sixNegative a b) (lineSlope a b x) x := by
  have h := xi_deriv a b hx
  have h' := (sixNegative_deriv (irregularXi a b x)).comp x h
  convert (hasDerivAt_id' x).mul (h.add h') using 1
  · rfl
  · simp only [lineSlope, Pi.add_apply, Function.comp_apply]
    field_simp
    ring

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

private theorem supporting (h : x ≤ y) :
    sixNegativeSlope x * (y-x) ≤ sixNegative y - sixNegative x := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hs := sixNegative_convex.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h
    (sixNegative_deriv x)
  rw [slope_def_field] at hs
  exact (le_div_iff₀ (sub_pos.mpr h)).mp hs

/-- The change of slope is multiplied by the larger ratio, whereas the
supporting line uses the smaller derivative. -/
private theorem slope_step (hb : 0 ≤ b) (hx : 0 < x) (hxy : x ≤ y)
    {K : ℝ} (hk : 0 ≤ K)
    (hK : sixNegativeSlope (irregularXi a b x) - sixNegativeSlope (irregularXi a b y) ≤
      K * (irregularXi a b x - irregularXi a b y))
    (hcurv : (1+b/x)^2*K ≤ 1+sixNegativeSlope (irregularXi a b y)) :
    lineSlope a b y ≤ lineSlope a b x := by
  let X := irregularXi a b x
  let Y := irregularXi a b y
  let L := Real.log y - Real.log x
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hx hxy)
  have hR : 0 ≤ 1+b/x := by positivity
  have hξ := xi_increment a hb hx hxy
  have hD : (1+b/x)*(sixNegativeSlope X - sixNegativeSlope Y) ≤ (1+sixNegativeSlope Y)*L := by
    calc
      _ ≤ (1+b/x)*(K*((1+b/x)*L)) :=
        mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hξ.2 hk)) hR
      _ = (1+b/x)^2*K*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcurv hL
  have he : X-Y = L + (b/x-b/y) := by unfold X Y L irregularXi; ring
  have he' := congrArg (fun z => sixNegativeSlope Y * z) he
  change Y+sixNegative Y - (1+b/y)*(1+sixNegativeSlope Y) ≤
    X+sixNegative X - (1+b/x)*(1+sixNegativeSlope X)
  linarith only [he, he', hD, supporting hξ.1]

/-- If r ≤ b/x then exp(1)*x ≥ 2+log x ≥ 2+r-T-d. Combined
with r*x ≤ d this contradicts the numerical choice of r. -/
private theorem ratio_bound {r T : ℝ} (hr : 0 < r) (hx : 0 < x)
    (ha : -0.157 ≤ a) (hb : b ≤ 0.157) (h : irregularXi a b x ≤ T)
    (hnum : 2.719*0.157 < r*(2+r-T-0.157)) : b/x ≤ r := by
  by_contra! hbr
  have hlog := Real.add_one_le_exp (1+Real.log x)
  rw [Real.exp_add, Real.exp_log hx] at hlog
  have he : Real.exp 1 ≤ 2.719 := by linarith only [Real.exp_one_lt_d9]
  unfold irregularXi at h
  have h1 : 2+r-T-0.157 ≤ 2.719*x := by
    linarith only [hbr, ha, h, hlog, mul_le_mul_of_nonneg_right he hx.le]
  linarith only [hnum, mul_le_mul_of_nonneg_left h1 hr.le, (lt_div_iff₀ hx).mp hbr, hb]

private theorem small_step (ha : -0.157 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 0.157)
    (hx : 0 < x) (hxy : x ≤ y) (h : irregularXi a b x ≤ 1) :
    lineSlope a b y ≤ lineSlope a b x := by
  have hh := ratio_bound (by norm_num : (0:ℝ) < 0.38) hx ha hb' h (by norm_num)
  refine slope_step hb hx hxy (by norm_num : (0:ℝ) ≤ 0.52)
    (slope_upper (xi_increment a hb hx hxy).1) ?_
  have hs : 1+b/x ≤ 1.38 := by linarith only [hh]
  linarith only [pow_le_pow_left₀ (by positivity) hs 2, (sixNegativeSlope_mem (irregularXi a b y)).1]

private theorem middle_step (ha : -0.157 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 0.157)
    (hx : 0 < x) (hxy : x ≤ y) (h : irregularXi a b x ≤ 1.5) (h' : 1 ≤ irregularXi a b y) :
    lineSlope a b y ≤ lineSlope a b x := by
  have hh := ratio_bound (by norm_num : (0:ℝ) < 0.53) hx ha hb' h (by norm_num)
  refine slope_step hb hx hxy (by norm_num : (0:ℝ) ≤ 0.52)
    (slope_upper (xi_increment a hb hx hxy).1) ?_
  have hs : 1+b/x ≤ 1.53 := by linarith only [hh]
  have h₁ : sixNegativeSlope 1 = 0.29 := by norm_num [sixNegativeSlope]
  linarith only [pow_le_pow_left₀ (by positivity) hs 2, slope_mono h', h₁]

/-- On an argument interval of length at most 1/2 the exponential
growth bound converts 1/4 into the secant factor 2/7. -/
private theorem short_growth (ht : 1.5 ≤ t) (htu : t ≤ u) (h : u-t ≤ 1/2) :
    sixNegativeSlope u - sixNegativeSlope t ≤
      (2/7 * (1+sixNegativeSlope t))*(u-t) := by
  have he : Real.exp (-((u-t)/4)) * (1+sixNegativeSlope u) ≤ 1+sixNegativeSlope t := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact slope_growth ht htu
  have h' := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((u-t)/4)))
    (add_nonneg zero_le_one (sixNegativeSlope_mem u).1)).trans he
  have hu : 1+sixNegativeSlope u ≤ (8/7)*(1+sixNegativeSlope t) := by
    linarith only [h', mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one (sixNegativeSlope_mem u).1)]
  linarith only [h', mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr htu)]

private theorem large_short (hb : 0 ≤ b) (hx : 0 < x) (hxy : x ≤ y) (hbx : b ≤ 0.86*x)
    (h : 1.5 ≤ irregularXi a b y) (hgap : irregularXi a b x-irregularXi a b y ≤ 1/2) :
    lineSlope a b y ≤ lineSlope a b x := by
  have hs : 1+b/x ≤ 1.86 := by linarith only [(div_le_iff₀ hx).mpr hbx]
  have hn := add_nonneg zero_le_one (sixNegativeSlope_mem (irregularXi a b y)).1
  refine slope_step hb hx hxy (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/7) hn)
    (short_growth h (xi_increment a hb hx hxy).1 hgap) ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hn (by linarith only [pow_le_pow_left₀ (by positivity) hs 2])

private theorem crossing (hx : 0 < x) (hxy : x ≤ y)
    (ht : t ∈ Icc (irregularXi a b y) (irregularXi a b x)) :
    ∃ z ∈ Icc x y, irregularXi a b z = t := by
  have hc : ContinuousOn (irregularXi a b) (Icc x y) :=
    fun z hz => (xi_deriv a b (hx.trans_le hz.1)).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' hxy hc ht

private theorem large_step (hb : 0 ≤ b) (hx : 0 < x) (hxy : x ≤ y) (hbx : b ≤ 0.86*x)
    (h : 1.5 ≤ irregularXi a b y) :
    lineSlope a b y ≤ lineSlope a b x := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2*(irregularXi a b x-irregularXi a b y))
  induction n generalizing y with
  | zero =>
    exact large_short hb hx hxy hbx h (by push_cast at hn; linarith only [hn])
  | succ n ih =>
    push_cast at hn
    rcases le_total (irregularXi a b x-irregularXi a b y) (1/2) with hh | hh
    · exact large_short hb hx hxy hbx h hh
    obtain ⟨z,hz,he⟩ := crossing (a := a) (b := b) hx hxy (show irregularXi a b y+1/2 ∈ Icc _ _ from
      ⟨by linarith only, by linarith only [hh]⟩)
    exact (large_short hb (hx.trans_le hz.1) hz.2 (by linarith only [hbx,hz.1]) h
      (by linarith only [he])).trans
      (ih hz.1 (by linarith only [he,h]) (by linarith only [he,hn]))

private theorem above_one (ha : -0.157 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 0.157)
    (hx : 0 < x) (hxy : x ≤ y) (hbx : b ≤ 0.86*x) (h : 1 ≤ irregularXi a b y) :
    lineSlope a b y ≤ lineSlope a b x := by
  rcases le_total (irregularXi a b x) 1.5 with hl | hl
  · exact middle_step ha hb hb' hx hxy hl h
  rcases le_total 1.5 (irregularXi a b y) with hr | hr
  · exact large_step hb hx hxy hbx hr
  obtain ⟨z,hz,he⟩ := crossing hx hxy (show 1.5 ∈ Icc _ _ from ⟨hr,hl⟩)
  exact (middle_step ha hb hb' (hx.trans_le hz.1) hz.2 he.le h).trans
    (large_step hb hx hz.1 hbx he.ge)

theorem chord_concave (hu : 0 < u) (ha : -0.157 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ 0.157) (hbu : b ≤ 0.86*u) :
    ConcaveOn ℝ (Icc u w) (irregularCost sixNegative a b) := by
  have hd (x : ℝ) (hx : x ∈ Icc u w) := line_deriv a b (hu.trans_le hx.1)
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
  · exact small_step ha hb hb' hx0 hxy h
  rcases le_total 1 (irregularXi a b y) with h' | h'
  · exact above_one ha hb hb' hx0 hxy hbx h'
  obtain ⟨z,hz,he⟩ := crossing hx0 hxy (show 1 ∈ Icc _ _ from ⟨h',h⟩)
  exact (small_step ha hb hb' (hx0.trans_le hz.1) hz.2 he.le).trans
    (above_one ha hb hb' hx0 hz.1 hbx he.ge)

end JointEntropy.Hex
