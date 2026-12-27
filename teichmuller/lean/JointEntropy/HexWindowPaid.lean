import JointEntropy.HexWindowDefs

/-! Transfer the paid rebate from the right endpoint and the certified
lower bound a to the actual pair (b,A) by one convex combination with
zero. This does not require division by e, including when e vanishes. -/
namespace JointEntropy.Hex

theorem Window.paid_mono {a a₀ D s L N k md mg e g l r b A : ℝ}
    (hw : Window a a₀ D s L N k md mg e g l r) (hb : b ∈ Set.Icc l r)
    (hb0 : 0 < b) (ha : a ≤ A) :
    b*g ≤ A*(1-Real.exp (-(b*e/(2.0472*A)))) := by
  have ha0 := hw.ha
  have hr := hb0.trans_le hb.2
  have hA := ha0.trans_le ha
  let θ := b*a/(r*A)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := (div_le_one (mul_pos hr hA)).mpr (mul_le_mul hb.2 ha ha0.le hr.le)
  have he := convexOn_exp.2 (Set.mem_univ (-(r*e/(2.0472*a)))) (Set.mem_univ (0:ℝ))
    hθ (sub_nonneg.mpr hθ') (by ring)
  have hx : θ * (-(r*e/(2.0472*a))) = -(b*e/(2.0472*A)) := by
    unfold θ
    field_simp
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hx,
    Real.exp_zero, mul_one] at he
  calc
    _ = A*θ/a*(r*g) := by unfold θ; field_simp
    _ ≤ A*θ/a*(a*(1-Real.exp (-(r*e/(2.0472*a))))) :=
      mul_le_mul_of_nonneg_left hw.paid (by positivity)
    _ = A*(θ*(1-Real.exp (-(r*e/(2.0472*a))))) := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha0.ne', mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [he]) hA.le

end JointEntropy.Hex
