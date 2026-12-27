import JointEntropy.HexSmallDefs
import JointEntropy.PairCurve
import JointEntropy.PairProfile

/-! The ordinary pairing profile gives regularity for every price translate.
The sharper six-dimensional bound is propagated separately, with the same
displacement and row parameters on the two summands. -/
namespace JointEntropy.Hex

theorem controlled : Pairing.Controlled chargePlan price offset := by
  refine ⟨(positiveSlope_continuous _).add (slope_continuous.comp continuous_neg),
    price_deriv, price_extra, ?_⟩
  intro z x y a b h
  have hn := mul_nonneg (mul_nonneg (Real.exp_pos (-z)).le h.hy.1) (price_extra b).1
  refine (sub_le_self _ hn).trans ?_
  have hx : x ≤ 1.8502 := h.hx.2.trans (by norm_num [Pairing.L, chargePlan])
  exact (mul_le_mul hx (price_extra a).2 (price_extra a).1 (by norm_num)).trans
    (by change (1.8502:ℝ)*1.0472 ≤ z+2; linarith only [h.hz])

theorem shifted_deriv (ξ t : ℝ) :
    HasDerivAt (fun x => price (x+ξ)) (1+offset (t+ξ)) t := by
  simpa only [Function.comp_def, mul_one] using
    (price_deriv (t+ξ)).comp t ((hasDerivAt_id' t).add_const ξ)

theorem price_profile (ξ : ℝ) :
    Pairing.Profile chargePlan 1 (fun x => price (x+ξ)) := by
  have he (x : ℝ) := (shifted_deriv ξ x).deriv
  refine ⟨zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simpa only [one_mul, add_sub_add_right_eq_sub] using
      (controlled.secant (add_le_add_left h ξ)).1
  · intro a b h
    simpa only [mul_one, add_sub_add_right_eq_sub] using
      (controlled.secant (add_le_add_left h ξ)).2
  · intro t
    rw [he]
    exact shifted_deriv ξ t
  · intro z x y a b h
    have hp : Pairing.Pair chargePlan.d z x y (a+ξ) (b+ξ) :=
      ⟨h.hz, h.hx, h.hy, h.gap, add_le_add_left h.move _,
        by rw [add_sub_add_right_eq_sub]; exact h.displacement⟩
    rw [he, he, add_sub_cancel_left, add_sub_cancel_left, one_mul]
    exact controlled.2.2.2 hp

theorem Fine.attach {l s : ℝ} {f g : ℝ → ℝ} (ff : Fine l f) (fg : Fine 1 g)
    (hf : Pairing.Profile chargePlan l f) (hg : Pairing.Profile chargePlan 1 g) (hs : 0 ≤ s) :
    Fine (l+s) (fun x => f x+s*g x) := by
  intro u y Y a b e hu hy hY hshift he hpos
  have hd (t : ℝ) := ((hf.diff t).fun_add ((hg.diff t).const_mul s)).deriv
  rw [hd, hd]
  convert add_le_add (ff hu hy hY hshift he hpos)
    (mul_le_mul_of_nonneg_left (fg hu hy hY hshift he hpos) hs) using 1 <;> ring

end JointEntropy.Hex
