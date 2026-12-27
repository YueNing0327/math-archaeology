import JointEntropy.HexLargeDefs

/-! six-large.md §3. The branch charged to a bad row extends to both
endpoints by keeping the boosted price even at zero displacement.
It is not the price of a good row at that endpoint. -/
open Set
namespace JointEntropy.Hex

variable {b h D s J e g md mg l v : ℝ}

private theorem dual_support (x t : ℝ) :
    sixNegative t + sixNegativeSlope t * (x-t) ≤ sixNegative x := by
  rcases lt_trichotomy x t with h | h | h
  · have hs := sixNegative_convex.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h
      (sixNegative_deriv t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := sixNegative_convex.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h
      (sixNegative_deriv t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- Support at log of the mixture. The error is a nonnegative multiple
of the Jensen gap for x log x. Zero lengths require no division. -/
private theorem weighted_dual_convex :
    ConvexOn ℝ (Ici (0:ℝ)) (fun x => x*sixNegative (Real.log x)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u w hu hw huw
  have hH := H_concave.2 hx hy hu hw huw
  simp only [smul_eq_mul, H, Real.negMulLog] at hH ⊢
  let T := Real.log (u*x+w*y)
  have h₁ := mul_le_mul_of_nonneg_left (dual_support (Real.log x) T)
    (mul_nonneg hu (mem_Ici.mp hx))
  have h₂ := mul_le_mul_of_nonneg_left (dual_support (Real.log y) T)
    (mul_nonneg hw (mem_Ici.mp hy))
  have h₃ := mul_le_mul_of_nonneg_left hH (sixNegativeSlope_mem T).1
  unfold T at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem retained_convex : ConvexOn ℝ (Ici (0:ℝ)) retained :=
  (cutPsi_convex (by norm_num : (1:ℝ) ≤ 2.0472)).add weighted_dual_convex

theorem boostPrice_convex (hb : b ∈ Icc (0:ℝ) 1) (md mg : ℝ) :
    ConvexOn ℝ univ (boostPrice b md mg) := by
  have hP := positivePrice_convex (by norm_num : (1:ℝ) ≤ 2.0472)
  exact ((hP.sup (convexOn_const mg convex_univ)).smul (sub_nonneg.mpr hb.2)).add
    ((hP.sup (convexOn_const md convex_univ)).smul hb.1)

theorem badNet_concave (hc : RowCheck b h D s J e g md mg) (hl : 0 ≤ l) :
    ConcaveOn ℝ (Icc (0:ℝ) (l/2)) (badNet b h s J e md mg l) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u w hu hw huw
  let ξ := fun t : ℝ => -Real.log l + 2*Real.log 2*(t/l)
  have hP := (boostPrice_convex (Ioc_subset_Icc_self hc.hb) md mg).2
    (mem_univ (ξ x)) (mem_univ (ξ y)) hu hw huw
  have hR := retained_convex.2
    (mem_Ici.mpr (show 0 ≤ l-x by linarith only [hl, hx.2]))
    (mem_Ici.mpr (show 0 ≤ l-y by linarith only [hl, hy.2])) hu hw huw
  simp only [smul_eq_mul] at hP hR ⊢
  have hξ : u*ξ x+w*ξ y = ξ (u*x+w*y) := by
    unfold ξ
    linear_combination -Real.log l * huw
  rw [hξ] at hP
  rw [show u*(l-x)+w*(l-y) = l-(u*x+w*y) by linear_combination l * huw] at hR
  unfold ξ at hP
  unfold badNet
  linarith only [mul_le_mul_of_nonneg_left hP hl, mul_le_mul_of_nonneg_left hR hc.hh,
    congrArg (fun t => t * (psi l - e*(1-b)*l)) huw]

end JointEntropy.Hex
