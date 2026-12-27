import JointEntropy.PentNormalLowerSupport
open Set Real Teichmuller
namespace JointEntropy.PentLower
set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem contact_power : (1-0.1008:ℝ)^(9.41:ℝ) ∈ Icc (0.3679491:ℝ) 0.3679492 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),show (9.41:ℝ)*(↑(100:ℕ)) = ((941:ℕ):ℝ) by norm_num,
      Real.rpow_natCast];norm_num
  · apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num),show (9.41:ℝ)*(↑(100:ℕ)) = ((941:ℕ):ℝ) by norm_num,
      Real.rpow_natCast];norm_num

theorem contact :
    let g := Ten.grad 9.41 0.1008
    0 < g ∧ heightFactor 9.41 0.1008 ≤ 5*g-5-0.1008*g^5/4 := by
  intro g
  have h : g ∈ Icc (2.50954:ℝ) 2.50955 := by
    unfold g Ten.grad
    have h1 := contact_power.1
    have h2 := contact_power.2
    generalize (1-0.1008:ℝ)^(9.41:ℝ) = t at *
    constructor
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.1008)]
      linarith only [h2]
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.1008)]
      linarith only [h1]
  have hg : 0 < g := by linarith only [h.1]
  refine ⟨hg,?_⟩
  unfold heightFactor
  linarith only [h.1,pow_le_pow_left₀ hg.le h.2 5,contact_power.1]

private theorem log_support {v g : ℝ} (hv : 0 < v) (hg : 0 < g) :
    5*g-5-0.1008*g^5/4+g*(log (2/v)-log (2/0.1008)) ≤ 4*((4/v)^(1/(4:ℝ))-1)-1 := by
  let r := (4/v)^(1/(4:ℝ))
  have hr : 0 < r := by unfold r;positivity
  have h1 := Real.log_le_sub_one_of_pos (show 0 < r/g by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 0.1008*g^4/4 by positivity)
  rw [log_div hr.ne' hg.ne'] at h1
  rw [log_div (by positivity) (by norm_num),log_mul (by norm_num) (by positivity),log_pow] at h2
  have he : log (2/v)-log (2/0.1008) = 4*log r + log 0.1008 - log 4 := by
    unfold r
    rw [log_rpow (by positivity),log_div (by norm_num) hv.ne',log_div (by norm_num) (by norm_num),
      log_div (by norm_num) hv.ne'];ring
  have h3 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_sub g (r/g),mul_div_cancel₀ _ hg.ne'] at h3
  rw [he]
  change _ ≤ 4*(r-1)-1
  norm_num only [Nat.cast_ofNat] at h2
  linarith only [h3,mul_le_mul_of_nonneg_left h2 hg.le]

theorem short_bound {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 0.16) :
    heightFactor 9.41 v ≤ 4*((4/v)^(1/(4:ℝ))-1)-1 :=
  (height_support (p := 9.41) (x := 0.1008) (by norm_num) (by norm_num) hv).trans
    ((add_le_add contact.2 le_rfl).trans (log_support hv.1 contact.1))

end JointEntropy.PentLower
