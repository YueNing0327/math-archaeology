import JointEntropy.HexSmallDefs

/-! Six-small-slope §1: lower the log-length ratio at fixed slope gap. -/
namespace JointEntropy.Hex

theorem y_drop {S Δ y Y m : ℝ} (hS : S ≤ 1.851) (hΔ : 0 ≤ Δ) (hy : 0 ≤ y)
    (hy' : y ≤ Y) (hm : m ∈ Set.Icc (0:ℝ) 1.0472) :
    -Real.exp (-Y)*(S+Y-Δ)*m-Y ≤ -Real.exp (-y)*(S+y-Δ)*m-y := by
  let f (t : ℝ) := -Real.exp (-t)*(S+t-Δ)*m-t
  let f' (t : ℝ) := Real.exp (-t)*((S+t-Δ-1)*m)-1
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have ht := hasDerivAt_id' t
    convert (((ht.neg.exp.neg.mul ((ht.const_add S).sub_const Δ)).mul_const m).sub ht) using 1
    simp only [f', Pi.neg_apply]
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t _
    have h₁ : S+t-Δ-1 ≤ Real.exp (t-0.149) := by
      linarith only [hS, hΔ, Real.add_one_le_exp (t-0.149)]
    have h₂ : m ≤ Real.exp 0.149 := by
      linarith only [hm.2, Real.add_one_le_exp 0.149]
    have h := mul_le_mul h₁ h₂ hm.1 (Real.exp_pos _).le
    rw [← Real.exp_add, sub_add_cancel] at h
    unfold f'
    rw [sub_nonpos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t), mul_one]
    exact h
  exact hanti hy (hy.trans hy') hy'

end JointEntropy.Hex
