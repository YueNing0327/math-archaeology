import JointEntropy.TenCompPhi
import JointEntropy.TenCompProfile
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
Continuity across an empty base and comparison at fixed mass. A profile of
mass zero need not be zero, but its value does not depend on the tag.
-/

open Set Filter Topology
namespace JointEntropy.Ten.Comp

variable {l d d' a t : ℝ} {f g : ℝ → ℝ}

private theorem const_profile_zero (hf : Profile 0 f) (x : ℝ) : f x = f 0 := by
  rcases le_total 0 x with h | h <;> linarith only [hf.lower h, hf.upper h]

private theorem profile_abs_bound (hg : Profile 1 g) (x y : ℝ) :
    |g x - g y| ≤ 1.431 * |x-y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hg.lower h, h], by linarith only [hg.upper h]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hg.upper h], by linarith only [hg.lower h, h]⟩

/-- The singularity of the logarithmic tag is harmless after scaling by
the mass. The majorant is continuous even at zero. -/
private theorem scaled_log_profile (hg : Profile 1 g) (a : ℝ) :
    ContinuousAt (fun x : ℝ => x*g (Real.log x - a)) 0 := by
  let major (x : ℝ) := |x| * |g (-a)| + 1.431 * |x*Real.log x|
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

private theorem flow_empty_at_zero (hf : Profile 0 f) (hg : Profile 1 g) (a : ℝ) :
    ContinuousAt (flow 0 0 a f g) 0 := by
  have heq : flow 0 0 a f g =
      fun x : ℝ => f 0 + x*g (Real.log x-a) + x*phi a := by
    funext x
    simp only [flow, bill, refund, tag, JointEntropy.Comp.tag, zero_add, const_profile_zero hf]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [mul_div_cancel_right₀ _ hx]
  rw [heq]
  exact ((scaled_log_profile hg a).const_add _).add (continuousAt_id.mul continuousAt_const)

/-- No restrictions on the entering price are needed for continuity. -/
theorem flow_continuous (hf : Profile l f) (hg : Profile 1 g)
    (h0 : Valid l d) (ht : 0 ≤ t) : ContinuousOn (flow l d a f g) (Icc 0 t) := by
  rcases ht.eq_or_lt with rfl | _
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
  exact (((hf.continuous.continuousAt.comp hr).add
    (continuousAt_id.mul (hg.continuous.continuousAt.comp hr))).add
    (hlx.mul (phi_continuous.continuousAt.comp hu))).continuousWithinAt

private theorem phi_secant {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.log 2))
    (hy : y ∈ Icc (0:ℝ) (Real.log 2)) (hxy : x ≤ y) :
    phi y - phi x ≤ 0.10*(y-x) := by
  refine (convex_Icc 0 (Real.log 2)).image_sub_le_mul_sub_of_deriv_le
    phi_continuous.continuousOn ?_ ?_ x hx y hy hxy
  · intro u hu
    exact (phi_deriv (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(phi_deriv (interior_subset hu)).deriv]
    exact slope_le (interior_subset hu)

/-- At fixed mass a larger displacement costs at least 0.90 per unit after
the compensation. The case l = 0 forces both displacements to vanish. -/
theorem bill_drop (hf : Profile l f) (hd : Valid l d) (hd' : Valid l d')
    (hle : d ≤ d') : bill l d' f + 0.90*(d'-d) ≤ bill l d f := by
  rcases hf.nonneg.eq_or_lt with h | hl
  · subst l
    have he : d = d' := by linarith only [hd.1, hd'.2, hle]
    simp [he]
  have hu : d/l ∈ Icc (0:ℝ) (Real.log 2) :=
    ⟨div_nonneg hd.1 hl.le, (div_le_iff₀ hl).mpr hd.2⟩
  have hu' : d'/l ∈ Icc (0:ℝ) (Real.log 2) :=
    ⟨div_nonneg hd'.1 hl.le, (div_le_iff₀ hl).mpr hd'.2⟩
  have hratio := div_le_div_of_nonneg_right hle hl.le
  have hphi := mul_le_mul_of_nonneg_left (phi_secant hu hu' hratio) hl.le
  have htag := hf.lower (sub_le_sub_left hratio (Real.log l))
  unfold bill tag JointEntropy.Comp.tag refund
  linarith only [hphi, htag, mul_div_cancel₀ d hl.ne', mul_div_cancel₀ d' hl.ne']

theorem bill_anti (hf : Profile l f) (hd : Valid l d) (hd' : Valid l d')
    (hle : d ≤ d') : bill l d' f ≤ bill l d f := by
  linarith only [bill_drop hf hd hd' hle, hle]

end JointEntropy.Ten.Comp
