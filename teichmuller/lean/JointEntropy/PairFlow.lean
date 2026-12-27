import JointEntropy.PairDefs
import JointEntropy.PairProfile
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A differentiable profile needs no one-sided continuation to compute
the moving marginal. Only the zero base requires a separate continuity
argument, since its tag need not converge. -/

open Set Filter Topology
namespace JointEntropy.Pairing

variable {P : Plan} {l d e a s : ℝ} {f g : ℝ → ℝ}

/-- Freeze the added labels at time s, then differentiate the remaining
linear change of mass and the motion of the tag separately. -/
theorem flow_deriv (h : 0 < l+s) (_hv : Valid (l+s) (d+a*s)) (_ha : Step P a)
    (hf : Profile P l f) (hg : Profile P 1 g) (hs : 0 ≤ s) :
    HasDerivAt (flow l d a f g)
      (margin (l+s) (d+a*s) a (fun z => f z+s*g z) g) s := by
  have hu := Comp.axis_deriv (d := d) (b := a) h
  have h₁ := ((hf.attach hg hs).diff (Comp.axis l d a s)).comp s hu
  have h₂ := ((hasDerivAt_id' s).sub_const s).mul ((hg.diff (Comp.axis l d a s)).comp s hu)
  convert h₁.add h₂ using 1
  · funext t
    simp only [flow, bill, tag, Pi.add_apply, Pi.mul_apply, Comp.axis, Function.comp_apply]
    ring
  · simp only [margin, tag, Comp.axis, Comp.ratio, Function.comp_apply]
    ring

theorem bill_anti (hf : Profile P l f) (_hl : Valid l d) (_hu : Valid l e)
    (h : d ≤ e) : bill l e f ≤ bill l d f := by
  have he := sub_le_sub_left (div_le_div_of_nonneg_right h hf.nonneg) (Real.log l)
  exact sub_nonneg.mp ((mul_nonneg hf.nonneg (sub_nonneg.mpr he)).trans (hf.lower he))

private theorem const_profile_zero (hf : Profile P 0 f) (x : ℝ) : f x = f 0 := by
  rcases le_total 0 x with h | h <;> linarith only [hf.lower h, hf.upper h]

private theorem profile_abs_bound (hg : Profile P 1 g) (x y : ℝ) :
    |g x - g y| ≤ (1+P.M) * |x-y| := by
  have hp : 0 ≤ 1+P.M := add_nonneg zero_le_one P.hm
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hg.lower h, h, mul_nonneg hp (sub_nonneg.mpr h)],
      by linarith only [hg.upper h]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hg.upper h],
      by linarith only [hg.lower h, h, mul_nonneg hp (sub_nonneg.mpr h)]⟩

/-- The singularity of the logarithmic tag is harmless after scaling by
the mass. The majorant is continuous even at zero. -/
private theorem scaled_log_profile (hg : Profile P 1 g) (a : ℝ) :
    ContinuousAt (fun x : ℝ => x*g (Real.log x - a)) 0 := by
  let major (x : ℝ) := |x| * |g (-a)| + (1+P.M) * |x*Real.log x|
  have hc : Continuous major :=
    (continuous_id'.abs.mul continuous_const).add (continuous_const.mul Real.continuous_mul_log.abs)
  have hlim : Tendsto major (𝓝 0) (𝓝 0) := by simpa [major] using hc.tendsto 0
  have hbound (x : ℝ) : ‖x*g (Real.log x - a)‖ ≤ major x := by
    have h := profile_abs_bound hg (Real.log x - a) (-a)
    rw [sub_neg_eq_add, sub_add_cancel] at h
    have h' := (abs_sub_abs_le_abs_sub (g (Real.log x-a)) (g (-a))).trans h
    unfold major
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    linarith only [mul_le_mul_of_nonneg_left h' (abs_nonneg x)]
  unfold ContinuousAt
  simp only [zero_mul]
  exact squeeze_zero_norm hbound hlim

private theorem flow_empty_at_zero (hf : Profile P 0 f) (hg : Profile P 1 g) (a : ℝ) :
    ContinuousAt (flow 0 0 a f g) 0 := by
  have heq : flow 0 0 a f g =
      fun x : ℝ => f 0 + x*g (Real.log x-a) := by
    funext x
    simp only [flow, bill, tag, JointEntropy.Comp.tag, zero_add, const_profile_zero hf]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [mul_div_cancel_right₀ _ hx]
  rw [heq]
  exact (scaled_log_profile hg a).const_add _

/-- No restrictions on the entering price are needed for continuity. -/
theorem flow_continuous (hf : Profile P l f) (hg : Profile P 1 g)
    (h0 : Valid l d) (hs : 0 ≤ s) : ContinuousOn (flow l d a f g) (Icc 0 s) := by
  rcases hs.eq_or_lt with rfl | _
  · simp
  intro x hx
  by_cases h : l+x = 0
  · have hl : l = 0 := by linarith only [h, hf.nonneg, hx.1]
    have hx0 : x = 0 := by linarith only [h, hl]
    have hd : d = 0 := by linarith only [h0.1, h0.2, congrArg (Real.log 2 * ·) hl]
    subst l d x
    exact (flow_empty_at_zero hf hg a).continuousWithinAt
  have hlx : ContinuousAt (fun s : ℝ => l+s) x := continuousAt_const.add continuousAt_id
  have hu : ContinuousAt (fun s : ℝ => (d+a*s)/(l+s)) x :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div hlx h
  have hr : ContinuousAt (fun s : ℝ => tag (l+s) (d+a*s)) x := (hlx.log h).sub hu
  exact ((hf.continuous.continuousAt.comp hr).add
    (continuousAt_id.mul (hg.continuous.continuousAt.comp hr))).continuousWithinAt

end JointEntropy.Pairing
