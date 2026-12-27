import JointEntropy.TenTariff
import JointEntropy.TenSupportBase

/-! The short branch of ten-normal.md §4. The derivative of grad has
a numerator that increases up to 1/p and decreases afterwards. Checking
this numerator at the two endpoints avoids quadrature. -/

noncomputable section
open Set
namespace JointEntropy.Ten
variable {p v x : ℝ}

private def num (p v : ℝ) :=
  (1-v)^(p-1) * (1 + (p-1)*v + p^2*v^2) - 1

private theorem pull_rpow (e : ℝ) (hv : v < 1) :
    (1-v)^e = (1-v)^(e-1)*(1-v) := by
  rw [Real.rpow_sub_one (sub_pos.mpr hv).ne', div_mul_cancel₀ _ (sub_pos.mpr hv).ne']

private theorem num_deriv (p : ℝ) (hv : v < 1) :
    HasDerivAt (num p) ((1-v)^(p-1-1)*p*(p+1)*v*(1-p*v)) v := by
  have h := hasDerivAt_id' v
  have hr := (h.const_sub 1).rpow_const (p := p-1) (Or.inl (sub_pos.mpr hv).ne')
  have hc := (((h.const_mul (p-1)).const_add 1).add ((h.pow 2).const_mul (p^2)))
  convert (hr.mul hc).sub_const 1 using 1
  · rfl
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [pull_rpow (p-1) hv]
  ring

private theorem grad_deriv (p : ℝ) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    HasDerivAt (grad p) ((1-1/p) * num p v / v^2) v := by
  have h₁ : v < 1 := by linarith only [hv.2]
  have h := hasDerivAt_id' v
  have hr := (h.const_sub 1).rpow_const (p := p) (Or.inl (sub_pos.mpr h₁).ne')
  have hc := ((h.const_mul p).const_add 1).mul hr
  convert (((hc.const_sub 1).const_mul (1-1/p)).div h hv.1.ne') using 1
  · rfl
  simp only [Pi.mul_apply, num]
  rw [pull_rpow p h₁]
  ring

/-- The single rational comparison .94^4 < .8 covers the nonintegral
part of the exponent on the full window. -/
private theorem num_right (hp : p ∈ Icc (6.208:ℝ) 6.21) : 0 ≤ num p 0.2 := by
  have hr : (0.94:ℝ) < (0.8:ℝ)^(1/(4:ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  have hb : (0.8:ℝ)^5*0.94 ≤ (1-0.2:ℝ)^(p-1) := by
    rw [show (1-0.2:ℝ) = 0.8 by norm_num]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show p-1 ≤ ((5:ℕ):ℝ)+1/(4:ℝ) by norm_num; linarith only [hp.2]))
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hr.le (by positivity)
  have hq : 3.44 ≤ (1 + (p-1)*0.2 + p^2*0.2^2) := by
    linarith only [hp.1, sq_nonneg (p-6)]
  unfold num
  exact sub_nonneg.mpr ((by norm_num : (1:ℝ) ≤ (0.8:ℝ)^5*0.94*3.44).trans
    (mul_le_mul hb hq (by norm_num) (by positivity)))

private theorem num_nonneg (hp : p ∈ Icc (6.208:ℝ) 6.21) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    0 ≤ num p v := by
  have hp₀ : 0 < p := by linarith only [hp.1]
  let f' (w : ℝ) := (1-w)^(p-1-1)*p*(p+1)*w*(1-p*w)
  have hd (w : ℝ) (hw : w ≤ 0.2) : HasDerivAt (num p) (f' w) w :=
    num_deriv _ (by linarith only [hw])
  have hn (w : ℝ) (hw : w ∈ Icc (0:ℝ) 0.2) :
      0 ≤ (1-w)^(p-1-1)*p*(p+1)*w :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hw.2]) _)
      hp₀.le) (by positivity)) hw.1
  rcases le_total (p*v) 1 with h|h
  · have hm : MonotoneOn (num p) (Icc 0 v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
        (fun w hw => (hd w (hw.2.trans hv.2)).continuousAt.continuousWithinAt)
      · exact fun w hw => (hd w ((interior_subset hw).2.trans hv.2)).hasDerivWithinAt
      intro w hw
      obtain ⟨h₁,h₂⟩ := interior_subset hw
      exact mul_nonneg (hn w ⟨h₁,h₂.trans hv.2⟩)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h₂ hp₀.le).trans h))
    simpa [num] using hm (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le) hv.1.le
  have hm : AntitoneOn (num p) (Icc v 0.2) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc _ _)
      (fun w hw => (hd w hw.2).continuousAt.continuousWithinAt)
    · exact fun w hw => (hd w (interior_subset hw).2).hasDerivWithinAt
    intro w hw
    obtain ⟨h₁,h₂⟩ := interior_subset hw
    exact mul_nonpos_of_nonneg_of_nonpos (hn w ⟨hv.1.le.trans h₁,h₂⟩)
      (sub_nonpos.mpr (h.trans (mul_le_mul_of_nonneg_left h₁ hp₀.le)))
  exact (num_right hp).trans (hm (left_mem_Icc.mpr hv.2) (right_mem_Icc.mpr hv.2) hv.2)

theorem grad_mono (hp : p ∈ Icc (6.208:ℝ) 6.21) :
    MonotoneOn (grad p) (Ioc (0:ℝ) 0.2) := by
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hγ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr (by linarith only [hp.1]))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun w => (1-1/p)*num p w/w^2)
    (convex_Ioc _ _) (fun w hw => (grad_deriv p hw).continuousAt.continuousWithinAt)
  · exact fun w hw => (grad_deriv p (interior_subset hw)).hasDerivWithinAt
  exact fun w hw => div_nonneg (mul_nonneg hγ (num_nonneg hp (interior_subset hw))) (sq_nonneg w)

/-- Log-scale supporting line at any short width; in particular at the
rectangular contact. The reference width need not be an endpoint. -/
theorem height_support (hp : p ∈ Icc (6.208:ℝ) 6.21)
    (hx : x ∈ Ioc (0:ℝ) 0.2) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ heightFactor p x +
      grad p x * (Real.log (2/v) - Real.log (2/x)) :=
  height_support_of_mono hp (grad_mono hp) hx hv

end JointEntropy.Ten
end
