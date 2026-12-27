import Fawzi.ACostBlocks
import Fawzi.APencil

/-! Exact strict feasibility of the two square-grid pencils. -/
noncomputable section
namespace Fawzi.A
open Matrix

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem posDef_congruence {B T : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q)
    (hb : Bᵀ = B) (ht : T.PosDef) :
    (fromBlocks (T + q • (B * B)) (q • B) (q • B) (q • (1 : Matrix ι ι ℝ))).PosDef := by
  let V := fromBlocks (1 : Matrix ι ι ℝ) 0 B (1 : Matrix ι ι ℝ)
  let W := fromBlocks (1 : Matrix ι ι ℝ) 0 (-B) (1 : Matrix ι ι ℝ)
  have hv : W * V = 1 := by simp [V, W, fromBlocks_multiply, fromBlocks_one]
  have hi : Function.Injective V.mulVec := by
    intro x y h
    have hh := congrArg W.mulVec h
    rwa [mulVec_mulVec, mulVec_mulVec, hv, one_mulVec, one_mulVec] at hh
  have h := (diagBlocks_pd_iff.mpr
    ⟨ht, (PosDef.one.smul hq : (q • (1 : Matrix ι ι ℝ)).PosDef)⟩).conjTranspose_mul_mul_same hi
  simpa only [V, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, hb,
    transpose_zero, transpose_one, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul] using h

/-- A normalized exchange matrix B is a symmetric partial isometry. -/
theorem posDef_exchange {B : Matrix ι ι ℝ} {p q r : ℝ} (hq : 0 < q)
    (hp : q * r ^ 2 < p) (hb : Bᵀ = B) (hc : B * B * B = B) :
    (fromBlocks (p • (1 : Matrix ι ι ℝ)) ((q * r) • B) ((q * r) • B)
      (q • (1 : Matrix ι ι ℝ))).PosDef := by
  have hs : (1 - B * B).PosSemidef := by
    have he : (1 - B * B)ᵀ * (1 - B * B) = 1 - B * B := by
      rw [transpose_sub, transpose_one, transpose_mul, hb, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hc, sub_self, sub_zero]
    have h := posSemidef_conjTranspose_mul_self (1 - B * B)
    rw [conjTranspose_eq_transpose_of_trivial, he] at h
    exact h
  have ht : (p • (1 : Matrix ι ι ℝ) - (q * r ^ 2) • (B * B)).PosDef := by
    have hr : 0 ≤ q * r ^ 2 := mul_nonneg hq.le (sq_nonneg r)
    have h := (PosDef.one.smul (sub_pos.mpr hp)).add_posSemidef (hs.smul hr)
    rw [sub_smul, smul_sub, ← add_sub_assoc, sub_add_cancel] at h
    exact h
  have hbr : (r • B)ᵀ = r • B := by rw [transpose_smul, hb]
  have h := posDef_congruence hq hbr ht
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc q r r, ← sq r, sub_add_cancel,
    smul_smul] at h
  exact h

end

variable {a : ℕ}

private def mask (a : ℕ) (b : Bool) : Matrix (LeftIdx a) (LeftIdx a) ℝ :=
  fromBlocks 1 0 0 (if b then 0 else 1)

private def bridge (a : ℕ) (b : Bool) : Matrix (LeftIdx a) (RightIdx a) ℝ :=
  fromCols (mask a b) 0

private def exchange (a : ℕ) (b : Bool) : Matrix (GridIdx a) (GridIdx a) ℝ :=
  fromBlocks 0 (bridge a b) (bridge a b)ᵀ 0

private theorem exchange_symm (a : ℕ) (b : Bool) :
    (exchange a b)ᵀ = exchange a b := by
  simp [exchange, fromBlocks_transpose]

private theorem exchange_cube (a : ℕ) (b : Bool) :
    exchange a b * exchange a b * exchange a b = exchange a b := by
  have h : bridge a b * (bridge a b)ᵀ * bridge a b = bridge a b := by
    cases b <;> simp [bridge, mask, transpose_fromCols, fromCols_mul_fromRows,
      mul_fromCols, fromBlocks_multiply, fromBlocks_transpose]
  have ht : (bridge a b)ᵀ * bridge a b * (bridge a b)ᵀ = (bridge a b)ᵀ := by
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose h
  simp only [exchange, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, h, ht]

private theorem gridAt_zero (i j : Fin a) : gridAt 0 0 i j = 0 := by
  unfold gridAt
  cases gridIndex i j with
  | zero => rfl
  | succ k => simp [gridEntry]

private theorem gridU_diag (a : ℕ) (b : Bool) (d : ℝ) :
    gridU b 0 (d • 1) 0 (d • 1) = (if b then (d + d) / √2 else d) • bridge a b := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | j
  all_goals simp only [gridU, bridge, mask, fromCols_apply_inl,
    fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, gridLower,
    gridDiagonalR, gridDiagonalT, of_apply, gridB, gridC, gridAt_zero]
  all_goals simp
  all_goals cases b <;> by_cases hi : i = j <;> simp [Matrix.one_apply, hi]

private theorem gridX_diag (a : ℕ) (b : Bool) (d : ℝ) :
    gridX (a := a) b 0 (d • 1) = (if b then (d + d) / √2 else d) • exchange a b := by
  have h₁ : ((d • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)).toBlocks₁₁).toBlocks₁₁ = d • 1 := by
    ext i j
    simp [toBlocks₁₁, Matrix.one_apply]
  have h₂ : ((d • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)).toBlocks₁₁).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₁, toBlocks₁₂, Matrix.one_apply]
  have h₃ : ((d • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)).toBlocks₁₁).toBlocks₂₂ = d • 1 := by
    ext i j
    simp [toBlocks₁₁, toBlocks₂₂, Matrix.one_apply]
  simp only [gridX, h₁, h₂, h₃, gridU_diag, exchange, fromBlocks_smul, smul_zero,
    transpose_smul]

theorem pencilInt_posDef (ha : 0 < a) :
    (pencilInt (a := a) 0).PosDef := by
  have hn : 2 < gridN a := by
    unfold gridN
    exact_mod_cast (show 2 < 6 * a - 1 by omega)
  have he : (√2 : ℝ) • gridX (a := a) true 0 1 = (2 : ℝ) • exchange a true := by
    have hx := gridX_diag a true 1
    have hs : 0 < (√2 : ℝ) := by positivity
    simp only [one_smul, ↓reduceIte] at hx
    rw [hx, smul_smul, mul_div_cancel₀ _ hs.ne', one_add_one_eq_two]
  have hz : (0 : IntCoord a → ℝ) ∘ Sum.inr = 0 := rfl
  simp only [pencilInt, pencilIntH, hz, gridH_zero, Pi.zero_apply, trace_zero, sub_zero,
    mul_one, one_smul, add_zero, he, ← add_smul]
  have hp : (1 : ℝ) * 2 ^ 2 < gridN a + 2 := by linarith
  simpa only [one_smul, one_mul] using
    posDef_exchange zero_lt_one hp (exchange_symm a true) (exchange_cube a true)

theorem gridShift_pos (a : ℕ) : 0 < gridShift a := by
  unfold gridShift gridN
  positivity

theorem gridShift_cost (a : ℕ) :
    ((gridShift a) • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)).trace / 2 +
      gridShift a = 4 / 33 := by
  rw [trace_smul, trace_one, card_gridIdx, smul_eq_mul]
  change gridShift a * gridN a / 2 + gridShift a = _
  have h : 0 < gridN a + 2 := by unfold gridN; positivity
  unfold gridShift
  field_simp
  ring

theorem pencilOrig_posDef (a : ℕ) :
    (pencilOrig (a := a) 0).PosDef := by
  have hz : (0 : OrigCoord a → ℝ) ∘ Sum.inr = 0 := rfl
  have hdiag : gridLast ((gridShift a • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)
      ).toBlocks₁₁.toBlocks₁₂) = 0 := by
    have hzero : ((gridShift a • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)
        ).toBlocks₁₁.toBlocks₁₂) = 0 := by
      ext i j
      simp [toBlocks₁₁, toBlocks₁₂, Matrix.one_apply]
    rw [hzero]
    exact (gridLast_linear a).map_zero
  have h1 : (1 + 31 / 33) / 2 = (32 / 33 : ℝ) := by norm_num
  have h2 : 8 * (1 - 31 / 33) = (16 / 33 : ℝ) := by norm_num
  have h3 : oneBlock 0 = 0 := rfl
  simp only [pencilOrig, pencilOrigH, hz, gridH_zero, Pi.zero_apply, zero_add, one_mul,
    mul_zero, h1, h2, gridLMI, hdiag, zero_div, h3, diagBlocks_pd_iff, oneBlock_pd_iff]
  have hp : gridShift a * 1 ^ 2 < 32 / 33 + gridShift a := by linarith
  refine ⟨?_, ⟨by norm_num, gridShift_pos a⟩, by linarith [gridShift_cost a], by norm_num⟩
  rw [gridX_diag, ← add_smul]
  simpa only [mul_one, ite_eq_right Bool.false_ne_true] using
    posDef_exchange (gridShift_pos a) hp (exchange_symm a false) (exchange_cube a false)

end Fawzi.A
