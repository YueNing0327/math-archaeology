import Fawzi.AGridError
import Fawzi.ATail
import Fawzi.ASchurLocal
import Fawzi.AGridCost

/-! From the matrix identity at zero Schur residual to the high-order saving.
Both versions use the same argument.  Only local equations and limits are needed.
-/

noncomputable section

namespace Fawzi.A

open Filter Topology Matrix Asymptotics
open scoped Matrix.Norms.Frobenius

variable {a : ℕ}

/-- Translate row-major cell estimates with *arbitrary* tail bound into
the exact recurrence used by the backward and forward inductions. -/
theorem squareTail_of_grid_cells {x ε : ℝ} {A : Matrix (Fin a) (Fin a) ℝ}
    (cells : ∀ i j : Fin a, ∀ M : ℝ, 0 ≤ M →
      (∀ k, gridIndex i j < k → k ≤ a * a → |gridEntry x A k| ≤ M) →
      |A i j - gridAt x A i j ^ 2 / 2| ≤ ε * M) :
    SquareTail (gridEntry x A) (a * a) ε := by
  have step (i j : Fin a) (hi : gridIndex i j < a * a) :
      |gridEntry x A (gridIndex i j + 1) - gridEntry x A (gridIndex i j) ^ 2 / 2| ≤
        ε * tailMaximum (gridEntry x A) (gridIndex i j + 1) (a * a) hi := by
    rw [gridEntry_next]
    refine cells i j _ ?_ ?_
    · exact (abs_nonneg _).trans (abs_le_tailMaximum le_rfl hi)
    · exact fun _ hk hk' => abs_le_tailMaximum hk hk'
  intro k hk
  obtain ⟨⟨i,j⟩, he⟩ := (finProdFinEquiv (m := a) (n := a)).surjective ⟨k, hk⟩
  have hidx : gridIndex i j = k := congrArg Fin.val he
  subst k
  exact step i j hk

/-- Index zero is the scalar; all other inputs come from the upper-right block. -/
def gridChain (x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) : ℕ → ℝ :=
  gridEntry x Y.toBlocks₁₁.toBlocks₁₂

theorem gridChain_tendsto {Y : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (hY : Tendsto Y (𝓝 0) (𝓝 0)) (i : ℕ) (hi : i ≤ a * a) :
    Tendsto (fun x => gridChain x (Y x) i) (𝓝 0) (𝓝 0) := by
  cases i with
  | zero => exact tendsto_id
  | succ k =>
    obtain ⟨⟨i,j⟩, he⟩ := (finProdFinEquiv (m := a) (n := a)).surjective ⟨k, hi⟩
    have hidx : gridIndex i j = k := congrArg Fin.val he
    subst k
    simp only [gridChain, gridEntry_next]
    exact (((continuous_id (X := Matrix (GridIdx a) (GridIdx a) ℝ)).matrix_elem
      (.inl (.inl i)) (.inl (.inr j))).tendsto _).comp hY

def gridTolerance (x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) : ℝ :=
  ((a : ℝ)^2 + 6 * a) * (|x| + ‖Y‖)

theorem gridTolerance_nonneg (x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) :
    0 ≤ gridTolerance x Y := by
  unfold gridTolerance
  positivity

theorem gridTolerance_tendsto {Y : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (hY : Tendsto Y (𝓝 0) (𝓝 0)) :
    Tendsto (fun x => gridTolerance x (Y x)) (𝓝 0) (𝓝 0) := by
  have hs := (tendsto_id (x := 𝓝 (0 : ℝ))).abs.add hY.norm
  simpa only [gridTolerance, id_eq, abs_zero, norm_zero, add_zero, mul_zero] using
    (tendsto_const_nhds (x := ((a : ℝ)^2 + 6 * a))).mul hs

/-- The entire finite recurrence and the exact cost identity at a given
symmetric block solution. The estimate uses the Frobenius norm of the
whole matrix; individual blocks need no extra smallness hypotheses. -/
theorem grid_zero_data (ha : 0 < a) (c : ℝ) {integral : Bool} {x : ℝ}
    {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hy : Y.IsSymm) (h₁₂ : Y.toBlocks₁₂ = 0) (h₂₁ : Y.toBlocks₂₁ = 0)
    (hz : Y = gridX integral x Y * (1 + Y)⁻¹ * gridX integral x Y) :
    SquareTail (gridChain x Y) (a * a) (gridTolerance x Y) ∧
    gridCost c Y = x ^ 2 - (1 - c) * gridChain x Y (a * a) ^ 2 := by
  let R := Y.toBlocks₁₁.toBlocks₁₁
  let A := Y.toBlocks₁₁.toBlocks₁₂
  let T := Y.toBlocks₁₁.toBlocks₂₂
  have hs : Y.toBlocks₁₁.IsSymm := hy.submatrix Sum.inl
  rw [← fromBlocks_toBlocks Y.toBlocks₁₁, isSymm_fromBlocks_iff] at hs
  have hblock : fromBlocks R A Aᵀ T = Y.toBlocks₁₁ := by
    rw [show Aᵀ = Y.toBlocks₁₁.toBlocks₂₁ from hs.2.1]
    exact fromBlocks_toBlocks _
  have hfull : fromBlocks (fromBlocks R A Aᵀ T) 0 0 Y.toBlocks₂₂ = Y := by
    rw [hblock]
    simpa only [h₁₂, h₂₁] using fromBlocks_toBlocks Y
  have hzs : ZeroSchur (fromBlocks R A Aᵀ T) Y.toBlocks₂₂ (gridU integral x R A T) := by
    unfold ZeroSchur
    rw [hfull]
    exact hz
  have hT : T.IsSymm := hs.2.2.2
  have hR : R.IsSymm := hs.1
  constructor
  · have hη : |x| ≤ |x| + ‖Y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have entry (i j : GridIdx a) : |Y i j| ≤ |x| + ‖Y‖ :=
      (norm_apply_le_frobenius_norm Y i j).trans (le_add_of_nonneg_left (abs_nonneg _))
    refine squareTail_of_grid_cells fun i j M hM ht => ?_
    exact grid_error hT (block_squares_of_zero_schur hzs).1 i j
      ((abs_nonneg _).trans hη) hM hη
      (fun p q => entry (.inl (.inl p)) (.inl (.inl q)))
      (fun p q => entry (.inl (.inl p)) (.inl (.inr q)))
      (fun p q => entry (.inl (.inr p)) (.inl (.inr q))) ht
  · have he := cost_of_zero_schur c hzs (hR.fromBlocks rfl hT)
      (gridU_square_sum ha integral x R A T hR hT)
    rw [hfull] at he
    rw [gridChain, gridEntry_last ha]
    exact he

/-- Both the support estimate and the precise leading term on the zero-residual
branch, with no assumed symmetry, block structure, or separate cell estimate.
For the original pencil take c = 1/4; for the integer pencil take c = 0.
This theorem does not assert optimality away from the zero-residual branch. -/
theorem grid_zero_cost (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    {integral : Bool} {Y : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (hY : Tendsto Y (𝓝 0) (𝓝 0))
    (hz : ∀ᶠ x in 𝓝 0, Y x = gridX integral x (Y x) * (1 + Y x)⁻¹ * gridX integral x (Y x)) :
    (∀ᶠ x in 𝓝 (0 : ℝ), x ^ 2 - gridCost c (Y x) ≤ |x| ^ (2 ^ (a * a + 1)) ∧
      (x ≠ 0 → 0 < x ^ 2 - gridCost c (Y x))) ∧
    ((fun x => x ^ 2 - gridCost c (Y x) - 4 * (1 - c) * (x / 2) ^ (2 ^ (a * a + 1)))
      =o[𝓝 0] (fun x : ℝ => |x| ^ (2 ^ (a * a + 1)))) := by
  have hdata : ∀ᶠ x in 𝓝 (0 : ℝ),
      SquareTail (gridChain x (Y x)) (a * a) (gridTolerance x (Y x)) ∧
      gridCost c (Y x) = x ^ 2 - (1 - c) * gridChain x (Y x) (a * a) ^ 2 := by
    filter_upwards [hz, hY.eventually (eventually_zero_schur_structure (LeftIdx a) (RightIdx a))]
      with x he hs
    obtain ⟨hy, h₁₂, h₂₁, _⟩ := hs (gridU integral x (Y x).toBlocks₁₁.toBlocks₁₁
      (Y x).toBlocks₁₁.toBlocks₁₂ (Y x).toBlocks₁₁.toBlocks₂₂) he
    exact grid_zero_data ha c hy h₁₂ h₂₁ he
  have hδ : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ gridTolerance x (Y x) :=
    Eventually.of_forall fun _ => gridTolerance_nonneg _ _
  have hf : ∀ᶠ x in 𝓝 (0 : ℝ), gridChain x (Y x) 0 = x := Eventually.of_forall fun _ => rfl
  have hlim := gridTolerance_tendsto hY
  have hchain := gridChain_tendsto hY
  have hcell := hdata.mono fun _ he => he.1
  have hcost := hdata.mono fun _ he => he.2
  exact ⟨SquareTail.eventually_cost_of_tendsto (by linarith : 0 < 1 - c) (by linarith)
      hcell hδ hlim hchain hf hcost,
    SquareTail.cost_expansion hcell hδ hlim hchain hf hcost⟩

end Fawzi.A
