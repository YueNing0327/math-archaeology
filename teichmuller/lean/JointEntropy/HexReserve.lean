import JointEntropy.HexReserveEdge
import JointEntropy.HexSlope

/-! six-normal.md §5 (6). Use the supporting line at the larger argument,
so the price increment cancels against the extra displacement. This
proves monotonicity across all switches of the spliced price. -/
open Set
namespace JointEntropy.Hex

variable {β ξ η : ℝ}

private theorem upper_support {x y : ℝ} (h : x ≤ y) :
    sixNegative y - sixNegative x ≤ sixNegativeSlope y * (y-x) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have ht := sixNegative_convex.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h
    (sixNegative_deriv y)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at ht
  exact ht

theorem reserve_increase (β : ℝ) (hξ : 0 ≤ ξ) (h : ξ ≤ η) :
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) - saved β (-Real.log β+ξ) ≤
      (1+η)*sixNegativeSlope (-Real.log β+η) - saved β (-Real.log β+η) := by
  have hxy := add_le_add_right h (-Real.log β)
  have hm := slope_mono hxy
  have hsq := pow_le_pow_left₀ (le_max_right (sixNegativeSlope (-Real.log β+ξ)-β) 0)
    (max_le_max (sub_le_sub hm (le_refl β)) le_rfl) 2
  unfold saved
  linarith only [upper_support hxy, mul_le_mul_of_nonneg_left hm
    (add_nonneg zero_le_one hξ), hsq]

/-- Only the middle interval at maximal displacement remains for a
certificate. The analytic reserve itself uses displacement 0.157. -/
theorem reserve_of_middle
    (hc : ∀ β ∈ Icc (0.05:ℝ) 0.98, let ξ := min (Real.log 2) ((1/6)*(1-β)/β)
      (1+ξ)*sixNegativeSlope (-Real.log β+ξ) ≤ β-1-Real.log β+saved β (-Real.log β+ξ)) :
    Reserve := by
  intro β ξ hβ hξ
  have hcap : ξ ≤ min (Real.log 2) ((1/6)*(1-β)/β) :=
    hξ.2.trans (min_le_min le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hβ.2)) hβ.1.le))
  rcases le_total β 0.05 with h₁ | h₁
  · exact (reserve_narrow ⟨hβ.1,h₁⟩ ⟨hξ.1,hcap.trans (min_le_left _ _)⟩).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  rcases le_total 0.98 β with h₂ | h₂
  · exact (reserve_wide ⟨h₂,hβ.2⟩ ⟨hξ.1,hcap.trans (min_le_right _ _)⟩).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  exact sub_le_iff_le_add.mp ((reserve_increase β hξ.1 hcap).trans
    (sub_le_iff_le_add.mpr (hc β ⟨h₁,h₂⟩)))

end JointEntropy.Hex
