import JointEntropy.HexGeoBase
import JointEntropy.HexGeoYShift

/-! Concave inner shift and monotone outer price. The loss in composing
the two functions is F times the squared Lipschitz bound of the shift. -/
open Set Real
namespace JointEntropy.Hex.Eval
variable {u l r m : ℝ}

private theorem mix_variance {a b : ℝ} (hab : a+b = 1) (x y : ℝ) :
    a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
  calc
    _ = (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 := by rw [hab, one_mul]
    _ = _ := by ring

private theorem compose_shift {f : ℝ → ℝ} (hf : Monotone f)
    (hc : ConcaveOn ℝ univ (fun x => f x-F*x^2/2))
    (hu : u ∈ Icc 0 0.6932) (hl : 0 ≤ l) (t : ℝ) :
    ConcaveOn ℝ (Icc l r) (fun y => f (shift y u-t)-7.2*y^2/2) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz a b ha hb hab
  let X := shift y u-t
  let Y := shift z u-t
  have h₁ := hc.2 (mem_univ X) (mem_univ Y) ha hb hab
  have h₂ := (shift_concave hu).2 hy hz ha hb hab
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  have he : a*X+b*Y = a*shift y u+b*shift z u-t := by
    unfold X Y
    linarith only [congrArg (fun w => w*t) hab]
  have hm : f (a*X+b*Y) ≤ f (shift (a*y+b*z) u-t) :=
    hf (he.trans_le (sub_le_sub h₂ le_rfl))
  have hL : (X-Y)^2 ≤ 1.851^2*(y-z)^2 := by
    unfold X Y
    rw [sub_sub_sub_cancel_right]
    exact shift_lipschitz_sq hu (hl.trans hy.1) (hl.trans hz.1)
  have hbnd : F*(X-Y)^2 ≤ 7.2*(y-z)^2 := by
    unfold F
    linarith only [hL, sq_nonneg (y-z)]
  have hvar : F*(a*X^2+b*Y^2-(a*X+b*Y)^2) ≤ 7.2*(a*y^2+b*z^2-(a*y+b*z)^2) := by
    rw [mix_variance hab, mix_variance hab]
    linarith only [mul_le_mul_of_nonneg_left hbnd (mul_nonneg ha hb)]
  change a*(f X-7.2*y^2/2)+b*(f Y-7.2*z^2/2) ≤ f (shift (a*y+b*z) u-t)-7.2*(a*y+b*z)^2/2
  linarith only [h₁,hm,hvar]

theorem P_shift_concave (hu : u ∈ Icc 0 0.6932) (hl : 0 ≤ l) (t : ℝ) :
    ConcaveOn ℝ (Icc l r) (fun y => sixP sixNegative (shift y u-t)-7.2*y^2/2) := by
  refine compose_shift ?_ P_semiconcave hu hl t
  intro x y h
  exact sub_le_sub (positivePrice_mono (by norm_num) h) (sixNegative_mono (neg_le_neg h))

theorem J_shift_concave (hm : m ∈ Icc 0 M) (hu : u ∈ Icc 0 0.6932) (hl : 0 ≤ l) :
    ConcaveOn ℝ (Icc l r) (fun y => J m (shift y u)-7.2*y^2/2) := by
  have hj : Monotone (J m) := by
    intro x y h
    exact add_le_add (mul_le_mul_of_nonneg_left h hm.1)
      (mul_le_mul_of_nonneg_left (positivePrice_mono (by norm_num [F]) h)
        (sub_nonneg.mpr ((div_le_one (by norm_num [M] : 0 < M)).mpr hm.2)))
  simpa only [sub_zero] using compose_shift (r := r) hj (J_semiconcave hm) hu hl 0

end JointEntropy.Hex.Eval
