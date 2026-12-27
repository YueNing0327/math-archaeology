import JointEntropy.TenSupportBase

/-! Logarithmic concavity up to the five-dimensional cutoff 0.16. -/

noncomputable section
open Set
namespace JointEntropy.PentLower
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

private theorem grad_deriv (p : ℝ) (hv : v ∈ Ioc (0:ℝ) 0.16) :
    HasDerivAt (Ten.grad p) ((1-1/p) * num p v / v^2) v := by
  have h₁ : v < 1 := by linarith only [hv.2]
  have h := hasDerivAt_id' v
  have hr := (h.const_sub 1).rpow_const (p := p) (Or.inl (sub_pos.mpr h₁).ne')
  have hc := ((h.const_mul p).const_add 1).mul hr
  convert (((hc.const_sub 1).const_mul (1-1/p)).div h hv.1.ne') using 1
  · rfl
  simp only [Pi.mul_apply, num]
  rw [pull_rpow p h₁]
  ring

private theorem num_right (hp : p ∈ Icc (9.41:ℝ) 9.41) : 0 ≤ num p 0.16 := by
  have hb : (0.84:ℝ)^8*0.91 ≤ (1-0.16:ℝ)^(p-1) := by
    rw [show (1-0.16:ℝ) = 0.84 by norm_num]
    have ht : (0.91:ℝ) ≤ Real.sqrt 0.84 := by rw [Real.le_sqrt' (by norm_num)];norm_num
    rw [Real.sqrt_eq_rpow] at ht
    apply le_trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.84^8))
    rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num;linarith only [hp.2])
  have hq : 4.61 ≤ (1 + (p-1)*0.16 + p^2*0.16^2) := by
    linarith only [hp.1,sq_nonneg (p-9.41)]
  unfold num
  exact sub_nonneg.mpr ((by norm_num : (1:ℝ) ≤ (0.84:ℝ)^8*0.91*4.61).trans
    (mul_le_mul hb hq (by norm_num) (by positivity)))

private theorem num_nonneg (hp : p ∈ Icc (9.41:ℝ) 9.41) (hv : v ∈ Ioc (0:ℝ) 0.16) :
    0 ≤ num p v := by
  have hp₀ : 0 < p := by linarith only [hp.1]
  let f' (w : ℝ) := (1-w)^(p-1-1)*p*(p+1)*w*(1-p*w)
  have hd (w : ℝ) (hw : w ≤ 0.16) : HasDerivAt (num p) (f' w) w :=
    num_deriv _ (by linarith only [hw])
  have hn (w : ℝ) (hw : w ∈ Icc (0:ℝ) 0.16) :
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
  have hm : AntitoneOn (num p) (Icc v 0.16) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc _ _)
      (fun w hw => (hd w hw.2).continuousAt.continuousWithinAt)
    · exact fun w hw => (hd w (interior_subset hw).2).hasDerivWithinAt
    intro w hw
    obtain ⟨h₁,h₂⟩ := interior_subset hw
    exact mul_nonpos_of_nonneg_of_nonpos (hn w ⟨hv.1.le.trans h₁,h₂⟩)
      (sub_nonpos.mpr (h.trans (mul_le_mul_of_nonneg_left h₁ hp₀.le)))
  exact (num_right hp).trans (hm (left_mem_Icc.mpr hv.2) (right_mem_Icc.mpr hv.2) hv.2)

theorem grad_mono (hp : p ∈ Icc (9.41:ℝ) 9.41) :
    MonotoneOn (Ten.grad p) (Ioc (0:ℝ) 0.16) := by
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hγ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr (by linarith only [hp.1]))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun w => (1-1/p)*num p w/w^2)
    (convex_Ioc _ _) (fun w hw => (grad_deriv p hw).continuousAt.continuousWithinAt)
  · exact fun w hw => (grad_deriv p (interior_subset hw)).hasDerivWithinAt
  exact fun w hw => div_nonneg (mul_nonneg hγ (num_nonneg hp (interior_subset hw))) (sq_nonneg w)

/-- Supporting tangent in the coordinate u = log (2/v). -/
theorem height_support (hp : p ∈ Icc (9.41:ℝ) 9.41)
    (hx : x ∈ Ioc (0:ℝ) 0.16) (hv : v ∈ Ioc (0:ℝ) 0.16) :
    heightFactor p v ≤ heightFactor p x +
      Ten.grad p x * (Real.log (2/v)-Real.log (2/x)) := by
  have hm := grad_mono hp
  let F (w : ℝ) := heightFactor p w + Ten.grad p x * Real.log w
  let D (w : ℝ) := (Ten.grad p x - Ten.grad p w) / w
  have hd (w : ℝ) (hw : w ∈ Ioc (0:ℝ) 0.16) : HasDerivAt F (D w) w := by
    have hh := Ten.heightFactor_hasDerivAt p (v := w) ⟨hw.1, by linarith only [hw.2]⟩
    convert hh.add ((Real.hasDerivAt_log hw.1.ne').const_mul (Ten.grad p x)) using 1
    unfold D
    ring
  have h : F v ≤ F x := by
    rcases le_total v x with h | h
    · have sub : Icc v x ⊆ Ioc (0:ℝ) 0.16 :=
        fun _ hw => ⟨hv.1.trans_le hw.1, hw.2.trans hx.2⟩
      have hinc : MonotoneOn F (Icc v x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
          (fun w hw => (hd w (sub hw)).continuousAt.continuousWithinAt)
          (fun w hw => (hd w (sub (interior_subset hw))).hasDerivWithinAt) ?_
        intro w hw
        have hw' := interior_subset hw
        exact div_nonneg (sub_nonneg.mpr (hm (sub hw') hx hw'.2)) (sub hw').1.le
      exact hinc (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have sub : Icc x v ⊆ Ioc (0:ℝ) 0.16 :=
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

end JointEntropy.PentLower
end
