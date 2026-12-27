import JointEntropy.TenTariff

/-! The clipped entropy dual in dimension ten. The proof of optimality
uses the supporting line for x log x and the sign of the residual at
each cap. The location of T q relative to zero plays no role. -/
open Set
namespace JointEntropy.Ten

variable {q a b : ℝ}

theorem rate_mem (hq : admissible q) (t : ℝ) : rate q t ∈ Icc 0 q := by
  refine ⟨le_min (by linarith only [hq.1]) ?_, min_le_left _ _⟩
  refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) (by norm_num)
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _)

theorem rate_mono (q : ℝ) : Monotone (rate q) := by
  intro x y h
  refine min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub le_rfl (Real.exp_le_exp.mpr ?_)) (by norm_num))
  exact mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub h le_rfl) le_rfl) (by norm_num)

theorem rate_continuous (q : ℝ) : Continuous (rate q) := by
  unfold rate
  fun_prop

private theorem entropy_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u-v ≤ u*(Real.log u-Real.log v) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub u (v/u), mul_div_cancel₀ _ hu.ne'] at hm
  linarith only [hm]

private theorem E_tangent (hq : admissible q) (ha : a ∈ Icc 0 q) (hb : b ∈ Icc 0 q) :
    -(3.125/1.58)*Real.log (1-1.58*b)*(a-b) ≤ E a - E b := by
  have h := entropy_tangent (u := 1-1.58*a) (v := 1-1.58*b)
    (by linarith only [ha.2, hq.2]) (by linarith only [hb.2, hq.2])
  unfold E
  linarith only [h]

private theorem clip_sign (ha : a ∈ Icc 0 q) (t : ℝ) :
    let b := rate q t
    (a-b)*(t-T q + (3.125/1.58)*Real.log (1-1.58*b)) ≤ 0 := by
  dsimp only [rate]
  rcases le_total (t-T q) 0 with h | h
  · rw [max_eq_right h, mul_zero, Real.exp_zero, sub_self, zero_div,
      min_eq_right (ha.1.trans ha.2), mul_zero, sub_zero, sub_zero, Real.log_one,
      mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ha.1 h
  rw [max_eq_left h]
  let w := -(1.58/3.125)*(t-T q)
  rcases le_total q ((1-Real.exp w)/1.58) with hc | hc
  · rw [min_eq_left hc]
    have hz : Real.exp w ≤ 1-1.58*q := by
      linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 1.58)).mp hc]
    have hlog := Real.log_le_log (Real.exp_pos w) hz
    rw [Real.log_exp] at hlog
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.2) ?_
    unfold w at hlog
    linarith only [hlog]
  · rw [min_eq_right hc, mul_div_cancel₀ _ (by norm_num : (1.58:ℝ) ≠ 0),
      sub_sub_cancel, Real.log_exp]
    have he : t-T q + (3.125/1.58)*w = 0 := by unfold w; ring
    rw [he, mul_zero]

theorem B_affine (hq : admissible q) {a : ℝ} (ha : a ∈ Icc 0 q) (t : ℝ) :
    a*(t-T q)-E a ≤ B q t := by
  unfold B
  have hs := clip_sign ha t
  dsimp only at hs
  linarith only [hs, E_tangent hq ha (rate_mem hq t)]

theorem B_support (hq : admissible q) (x y : ℝ) :
    rate q x * (y-x) ≤ B q y - B q x := by
  have h := B_affine hq (rate_mem hq x) y
  unfold B at h ⊢
  linarith only [h]

theorem B_deriv (hq : admissible q) (t : ℝ) : HasDerivAt (B q) (rate q t) t :=
  hasDerivAt_of_supporting_slopes (rate_continuous q) (B_support hq) t

theorem B_nonneg (hq : admissible q) (t : ℝ) : 0 ≤ B q t := by
  simpa [E] using B_affine hq (a := 0) ⟨le_rfl, by linarith only [hq.1]⟩ t

theorem B_slope (hq : admissible q) {x y : ℝ} (h : x ≤ y) :
    B q y - B q x ≤ 0.431*(y-x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((rate_mem hq y).2.trans hq.2)
    (sub_nonneg.mpr h))
  linarith only [B_support hq y x]

theorem B_mono (hq : admissible q) : Monotone (B q) := by
  intro x y h
  exact sub_nonneg.mp ((mul_nonneg (rate_mem hq x).1 (sub_nonneg.mpr h)).trans (B_support hq x y))

end JointEntropy.Ten
