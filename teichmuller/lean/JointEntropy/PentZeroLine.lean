import JointEntropy.PentZeroSmall

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

/-- A tangent to -(t-a)log t, valid on the entire interval [a,1]. -/
def line (w D a x n t : ℝ) := (1-t)*w+(3-D)*t+(t-a)*n+(x-t)*(1-a/x)

theorem tangent (ha : a ∈ Icc (0:ℝ) v) (hv : v ≤ t) (ht : t ∈ Ioc (0:ℝ) 1)
    (hx : 0 < x) (hn : -log x ≤ y) (hω : 1.001*ω p v ≤ w+c)
    (hle : line w D a x y a ≤ b) (hhi : line w D a x y 1 ≤ b) :
    remainder p t v D 0 ≤ b+(1-t)*c := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have ha₁ := ha.2.trans hv
  have hlog := log_le_sub_one_of_pos (div_pos hx ht₀)
  rw [log_div hx.ne' ht₀.ne'] at hlog
  have hk := mul_le_mul_of_nonneg_left hlog ht₀.le
  rw [mul_sub t (x/t),mul_div_cancel₀ _ ht₀.ne'] at hk
  have hlog₂ := log_le_sub_one_of_pos (div_pos ht₀ hx)
  rw [log_div ht₀.ne' hx.ne'] at hlog₂
  have hl : line w D a x y t ≤ b := by
    unfold line at *
    rcases (ha₁.trans ht₁).eq_or_lt with h|h
    · rw [show t = 1 by linarith];exact hhi
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht₁),mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr ha₁)]
  simp only [remainder,add_zero,log_one,mul_zero]
  unfold line at hl
  have hd : x*(a/x) = a := mul_div_cancel₀ _ hx.ne'
  rw [show t/x = t*x⁻¹ from div_eq_mul_inv _ _] at hlog₂
  simp only [div_eq_mul_inv] at hl hd
  linarith only [hl,hk,hd,mul_le_mul_of_nonneg_left hlog₂ ha.1,
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ha₁),mul_le_mul_of_nonneg_left hω (sub_nonneg.mpr ht₁),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) (log_nonpos ht₀.le ht₁)]

theorem root_support (hu : 0 < u) (hg : 0 < z) : 3*z-z^3*u ≤ 2*√(1/u) := by
  let r := √(1/u)
  have hr : 0 < r := by unfold r; positivity
  have he : u*r^2 = 1 := by unfold r; rw [sq_sqrt (by positivity),mul_div_cancel₀ _ hu.ne']
  change _ ≤ 2*r
  linarith only [mul_nonneg (sq_nonneg (r-z)) (show 0 ≤ u*(2*r+z) by positivity),
    congrArg (fun x => x*r) he,congrArg (fun x => x*z) he]

theorem log_support (hu : 0 < u) (hg : 0 < z) (hM : 0 < L) :
    1+log z-z*u/L ≤ log (L/u) := by
  have h := log_le_sub_one_of_pos (show 0 < z*u/L by positivity)
  rw [log_div (by positivity) hM.ne',log_mul hg.ne' hu.ne'] at h
  rw [log_div hM.ne' hu.ne'];linarith

theorem smooth (hp : p ∈ Ioc (1:ℝ) 9.411) (hv : v ∈ Icc (0:ℝ) b) (hb : b ≤ 1) :
    1.001 * ω p v ≤ omegaUp b := by
  have hh := Real.rpow_le_rpow (sub_nonneg.mpr hb) (sub_le_sub_left hv.2 1) (zero_lt_one.trans hp.1).le
  refine le_trans ?_ (omega_up hp ⟨hv.1.trans hv.2,hb⟩)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _)
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp.1)).mpr hp.1.le))) (by norm_num)

end JointEntropy.Grid.PentProjection.Zero
