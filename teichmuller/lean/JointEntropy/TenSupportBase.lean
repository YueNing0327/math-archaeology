import JointEntropy.TenTariff

/-! Logarithmic supporting line for the short-height factor. The only
shape input is monotonicity of the slope on the specified closed-right
interval, not differentiability at either limiting endpoint of (0,1). -/

open Set
namespace JointEntropy.Ten

theorem heightFactor_hasDerivAt (p : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (heightFactor p) (-grad p v / v) v := by
  have hv₀ := hv.1
  have h₁ := sub_pos.mpr hv.2
  have hi := hasDerivAt_id' v
  have hc := hi.const_sub 1
  have hleft := (hc.const_mul (1-1/p)).div hi hv₀.ne'
  have hright := (hc.rpow_const (p := p) (.inl h₁.ne')).const_sub 1
  convert hleft.mul hright using 1
  · rfl
  · simp only [Pi.div_apply, grad, Real.rpow_sub_one h₁.ne']
    field_simp
    ring

theorem height_support_of_mono {p x v : ℝ} (_hp : p ∈ Icc (6.208:ℝ) 6.21)
    (hm : MonotoneOn (grad p) (Ioc (0:ℝ) 0.2))
    (hx : x ∈ Ioc (0:ℝ) 0.2) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ heightFactor p x +
      grad p x * (Real.log (2/v)-Real.log (2/x)) := by
  -- Once monotonicity is known, the support argument is independent of p's range.
  let F (w : ℝ) := heightFactor p w + grad p x * Real.log w
  let D (w : ℝ) := (grad p x - grad p w) / w
  have hd (w : ℝ) (hw : w ∈ Ioc (0:ℝ) 0.2) : HasDerivAt F (D w) w := by
    have hh := heightFactor_hasDerivAt p (v := w) ⟨hw.1, by linarith only [hw.2]⟩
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

end JointEntropy.Ten
