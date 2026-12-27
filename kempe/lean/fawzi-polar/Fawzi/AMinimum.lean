import Fawzi.ASchurMinimum
import Fawzi.ASchurLocal
import Fawzi.AGridCost
import Fawzi.APencil

/-! A local minimizing branch for each of the two explicit grids, with comparison
against every nearby feasible matrix. -/

open Matrix Filter Topology
noncomputable section
namespace Fawzi.A

def gridTerminalLinear (a : ℕ) : Matrix (GridIdx a) (GridIdx a) ℝ →ₗ[ℝ] ℝ where
  toFun Y := gridLast Y.toBlocks₁₁.toBlocks₁₂
  map_add' Y Y' := map_add (gridLast_linear a) Y.toBlocks₁₁.toBlocks₁₂ Y'.toBlocks₁₁.toBlocks₁₂
  map_smul' s Y := map_smul (gridLast_linear a) s Y.toBlocks₁₁.toBlocks₁₂

theorem grid_minimum (a : ℕ) (integral : Bool) (c : ℝ) :
    ∃ φ : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ, φ 0 = 0 ∧ Tendsto φ (𝓝 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), let Y := φ x
        let X := gridX integral x Y
        Y = X * (1 + Y)⁻¹ * X ∧ Y.IsSymm ∧ Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧
          (fromBlocks (1 + Y) X X Y).PosSemidef) ∧
      (∀ᶠ p : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ in 𝓝 0, let Y := p.2
        let X := gridX integral p.1 Y
        (fromBlocks (1 + Y) X X Y).PosSemidef → gridCost c (φ p.1) ≤ gridCost c Y) := by
  obtain ⟨φ, h0, ht, hz, hm⟩ := schur_minimum (gridX_linear a integral).toContinuousLinearMap
    (gridTerminalLinear a).toContinuousLinearMap c
  refine ⟨φ, h0, ht, ?_, ?_⟩
  · filter_upwards [hz, ht.eventually (eventually_zero_schur_structure (LeftIdx a) (RightIdx a))]
      with x hx h
    intro Y X
    have he : Y = X * (1 + Y)⁻¹ * X := hx
    let U := gridU integral x Y.toBlocks₁₁.toBlocks₁₁ Y.toBlocks₁₁.toBlocks₁₂ Y.toBlocks₁₁.toBlocks₂₂
    obtain ⟨hs, h₁, h₂, hp⟩ := h U he
    exact ⟨he, hs, h₁, h₂, mainBlock_of_zero_schur (gridX_isSymm integral x Y) hp he⟩
  · filter_upwards [hm] with p hp
    intro Y X h
    have hr := schur_of_mainBlock (gridX_isSymm integral p.1 Y) h
    exact (le_add_of_nonneg_right (div_nonneg hr.trace_nonneg (by norm_num : (0:ℝ) ≤ 4))).trans
      (hp hr)

end Fawzi.A
