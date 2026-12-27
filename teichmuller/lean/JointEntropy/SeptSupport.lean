import JointEntropy.SeptTariff
import JointEntropy.TenSupportBase
import JointEntropy.TenContact

/-! Seven-normal §§3–4. The slope derivative has a numerator increasing
up to 1/p and decreasing thereafter. Its sign at 1/5 follows from a
fourth-power comparison. This proves the tangent inequality on the entire
short interval, including the narrower rectangular branch. -/

noncomputable section
open Set
namespace JointEntropy.Sept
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

private theorem num_right (hp : p ∈ Icc (7.140:ℝ) 7.25) : 0 ≤ num p 0.2 := by
  have hr : (0.94:ℝ) < (0.8:ℝ)^(1/(4:ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  have hb : (0.8:ℝ)^6*0.94 ≤ (1-0.2:ℝ)^(p-1) := by
    rw [show (1-0.2:ℝ) = 0.8 by norm_num]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show p-1 ≤ ((6:ℕ):ℝ)+1/(4:ℝ) by norm_num; linarith only [hp.2]))
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hr.le (by positivity)
  have hq : 4.2 ≤ (1 + (p-1)*0.2 + p^2*0.2^2) := by
    linarith only [hp.1, sq_nonneg (p-7.140)]
  unfold num
  exact sub_nonneg.mpr ((by norm_num : (1:ℝ) ≤ (0.8:ℝ)^6*0.94*4.2).trans
    (mul_le_mul hb hq (by norm_num) (by positivity)))

private theorem num_nonneg (hp : p ∈ Icc (7.140:ℝ) 7.25) (hv : v ∈ Ioc (0:ℝ) 0.2) :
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

theorem grad_mono_wide (hp : p ∈ Icc (7.140:ℝ) 7.25) :
    MonotoneOn (grad p) (Ioc (0:ℝ) 0.2) := by
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hγ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr (by linarith only [hp.1]))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun w => (1-1/p)*num p w/w^2)
    (convex_Ioc _ _) (fun w hw => (grad_deriv p hw).continuousAt.continuousWithinAt)
  · exact fun w hw => (grad_deriv p (interior_subset hw)).hasDerivWithinAt
  exact fun w hw => div_nonneg (mul_nonneg hγ (num_nonneg hp (interior_subset hw))) (sq_nonneg w)

/-- Supporting tangent on a slightly larger shape window. -/
theorem height_support_wide {p x v : ℝ} (hp : p ∈ Icc (7.140:ℝ) 7.25)
    (hx : x ∈ Ioc (0:ℝ) 0.2) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ heightFactor p x +
      grad p x * (Real.log (2/v)-Real.log (2/x)) := by
  have hm := grad_mono_wide hp
  let F (w : ℝ) := heightFactor p w + grad p x * Real.log w
  let D (w : ℝ) := (grad p x - grad p w) / w
  have hd (w : ℝ) (hw : w ∈ Ioc (0:ℝ) 0.2) : HasDerivAt F (D w) w := by
    have hh := Ten.heightFactor_hasDerivAt p (v := w) ⟨hw.1, by linarith only [hw.2]⟩
    convert hh.add ((Real.hasDerivAt_log hw.1.ne').const_mul (grad p x)) using 1
    unfold D
    ring
  have h : F v ≤ F x := by
    rcases le_total v x with h | h
    · have sub : Icc v x ⊆ Ioc (0:ℝ) 0.2 :=
        fun _ hw => ⟨hv.1.trans_le hw.1, hw.2.trans hx.2⟩
      have hinc : MonotoneOn F (Icc v x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
          (fun w hw => (hd w (sub hw)).continuousAt.continuousWithinAt)
          (fun w hw => (hd w (sub (interior_subset hw))).hasDerivWithinAt) ?_
        intro w hw
        have hw' := interior_subset hw
        exact div_nonneg (sub_nonneg.mpr (hm (sub hw') hx hw'.2)) (sub hw').1.le
      exact hinc (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have sub : Icc x v ⊆ Ioc (0:ℝ) 0.2 :=
        fun _ hw => ⟨hx.1.trans_le hw.1, hw.2.trans hv.2⟩
      have hdec : AntitoneOn F (Icc x v) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc _ _)
          (fun w hw => (hd w (sub hw)).continuousAt.continuousWithinAt)
          (fun w hw => (hd w (sub (interior_subset hw))).hasDerivWithinAt) ?_
        intro w hw
        have hw' := interior_subset hw
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm hx (sub hw') hw'.1)) (sub hw').1.le
      exact hdec (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold F at h
  rw [Real.log_div (by norm_num) hv.1.ne', Real.log_div (by norm_num) hx.1.ne']
  linarith only [h]

theorem grad_mono (hp : p ∈ Icc (7.140:ℝ) 7.141) :
    MonotoneOn (grad p) (Ioc (0:ℝ) 0.2) :=
  grad_mono_wide ⟨by linarith only [hp.1], by linarith only [hp.2]⟩

theorem height_support (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hx : x ∈ Ioc (0:ℝ) 0.2) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ heightFactor p x +
      grad p x * (Real.log (2/v) - Real.log (2/x)) :=
  height_support_wide ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hx hv

/-- The slope cap is admissible on the entire bracket, even before
imposing the stationary equation. -/
theorem root_range_tight (hv : v ∈ Icc (0.1136:ℝ) 0.1137) :
    root v ∈ Ioo (1.7744:ℝ) 1.7748 := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have h5 : (root v)^5 = 2/v := by
    rw [root, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (5:ℝ) ≠ 0), Real.rpow_one]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 5 (by unfold root; positivity)
    rw [h5, lt_div_iff₀ hv0]
    linarith only [hv.2]
  · apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    rw [h5, div_lt_iff₀ hv0]
    linarith only [hv.1]

theorem root_range (hv : v ∈ Icc (0.1136:ℝ) 0.1137) :
    root v ∈ Ioo (1.774:ℝ) 1.776 := by
  obtain ⟨hl, hr⟩ := root_range_tight hv
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem contact_admissible (hv : Contact p v) : admissible (root v-1) := by
  obtain ⟨hl, hr⟩ := root_range hv.1
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

set_option exponentiation.threshold 1024 in
private theorem contact_left_power : (0.42269:ℝ) < (0.8864:ℝ)^(557/78:ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 78 (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
    show (557/78:ℝ)*78 = ((557:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

set_option exponentiation.threshold 512 in
private theorem contact_right_power : (0.8863:ℝ)^(7.140:ℝ) < 0.422403 := by
  apply lt_of_pow_lt_pow_left₀ 50 (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
    show (7.140:ℝ)*50 = ((357:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem contact_left (hp : p ∈ Icc (7.140:ℝ) 7.141) :
    grad p 0.1136 < root 0.1136 := by
  have hg : grad (557/78) 0.1136 < 1.7746 := by
    unfold grad Ten.grad
    rw [show (1:ℝ)-0.1136 = 0.8864 by norm_num]
    norm_num
    linarith only [contact_left_power]
  have hr : 1.7746 < root 0.1136 := by
    unfold root
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (5:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  exact lt_of_le_of_lt (Ten.grad_mono_p (by linarith only [hp.1])
    (by linarith only [hp.2] : p ≤ 557/78) (by norm_num)) (hg.trans hr)

theorem contact_right (hp : p ∈ Icc (7.140:ℝ) 7.141) :
    root 0.1137 < grad p 0.1137 := by
  have hg : 1.7748 < grad 7.140 0.1137 := by
    unfold grad Ten.grad
    rw [show (1:ℝ)-0.1137 = 0.8863 by norm_num]
    norm_num
    linarith only [contact_right_power]
  exact ((root_range_tight (v := 0.1137) (by norm_num)).2.trans hg).trans_le
    (Ten.grad_mono_p (by norm_num) hp.1 (by norm_num))

theorem contact_exists (hp : p ∈ Icc (7.140:ℝ) 7.141) : ∃ v, Contact p v := by
  have hc : ContinuousOn (fun x => grad p x - root x) (Icc (0.1136:ℝ) 0.1137) := by
    intro x hx
    have hx0 : 0 < x := by linarith only [hx.1]
    have hx1 : 0 < 1-x := by linarith only [hx.2]
    have hx2 : 0 < 2/x := by positivity
    apply ContinuousAt.continuousWithinAt
    unfold grad Ten.grad root
    fun_prop (disch := positivity)
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc (by norm_num) hc
    (show (0:ℝ) ∈ Icc (grad p 0.1136 - root 0.1136) (grad p 0.1137 - root 0.1137)
      from ⟨sub_nonpos.mpr (contact_left hp).le, sub_nonneg.mpr (contact_right hp).le⟩)
  exact ⟨v, hv, sub_eq_zero.mp heq⟩

end JointEntropy.Sept
end
