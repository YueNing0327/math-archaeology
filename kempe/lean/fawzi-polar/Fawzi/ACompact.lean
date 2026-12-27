import Fawzi.APencilDefs
import Mathlib.Tactic.FinCases

/-! No nonzero recession direction for either square-grid LMI. -/
namespace Fawzi.A
open Matrix
variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem column_zero {M : Matrix κ κ ℝ} (hM : M.PosSemidef)
    {j : κ} (hj : M j j = 0) (i : κ) : M i j = 0 := by
  have h : M *ᵥ Pi.single j 1 = 0 := by
    apply hM.dotProduct_mulVec_zero_iff.mp
    rw [star_trivial, single_dotProduct, one_mul, mulVec_single_one]
    exact hj
  rw [mulVec_single_one] at h
  exact congrFun h i

theorem bottom_zero {T U V H : Matrix κ κ ℝ}
    (hp : (fromBlocks T U V H).PosSemidef) (ht : H.trace = 0) : H = 0 ∧ U = 0 := by
  have hH : H.PosSemidef := hp.submatrix Sum.inr
  have hd (j : κ) : H j j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hH.diag_nonneg (i := k))).mp ht
      j (Finset.mem_univ _)
  constructor
  · exact Matrix.ext fun i j => column_zero hH (hd j) i
  · exact Matrix.ext fun i j => column_zero hp (j := Sum.inr j) (hd j) (Sum.inl i)

theorem no_ray_single_block (hκ : 2 < Fintype.card κ)
    {U V H : Matrix κ κ ℝ}
    (hp : (fromBlocks ((-H.trace) • (1 : Matrix κ κ ℝ) + (2 : ℝ) • H)
      U V H).PosSemidef) : H = 0 ∧ U = 0 := by
  have hb : H.PosSemidef := hp.submatrix Sum.inr
  have hu : ((-H.trace) • (1 : Matrix κ κ ℝ) + (2 : ℝ) • H).PosSemidef :=
    hp.submatrix Sum.inl
  have ht := hu.trace_nonneg
  rw [trace_add, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul] at ht
  have hc : (2 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
  apply bottom_zero hp
  apply le_antisymm _ hb.trace_nonneg
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hc) hh]

variable {a : ℕ}

theorem no_ray_cost_blocks {v x w : ℝ} {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hp : (gridLMI (v / 2) x (8 * (-v)) Y w).PosSemidef) :
    v = 0 ∧ w = 0 ∧ Y = 0 ∧ gridX false x Y = 0 := by
  have hb : (fromBlocks ((v / 2) • (1 : Matrix (GridIdx a) (GridIdx a) ℝ) + Y)
      (gridX false x Y) (gridX false x Y) Y).PosSemidef := hp.submatrix Sum.inl
  have hw : 0 ≤ w := hp.diag_nonneg (i := .inr (.inl (.inr ())))
  have hcost : 0 ≤ 8 * (-v) - Y.trace / 2 - w := hp.diag_nonneg (i := .inr (.inr (.inl ())))
  have hcap : 0 ≤ v / 2 - 8 * (-v) := hp.diag_nonneg (i := .inr (.inr (.inr ())))
  have ht := (show Y.PosSemidef from hb.submatrix Sum.inr).trace_nonneg
  exact ⟨by linarith, by linarith, bottom_zero hb (by linarith)⟩

theorem gridX_zero_forces_x (ha : 0 < a) {b : Bool} {x : ℝ}
    {Y : Matrix (GridIdx a) (GridIdx a) ℝ} (h : gridX b x Y = 0) : x = 0 := by
  let i : Fin a := ⟨0, ha⟩
  have ht : gridB x Y.toBlocks₁₁.toBlocks₁₂ i (gridLabel i i) = 0 :=
    congrFun (congrFun h (.inl (.inl i))) (.inr (.inr (gridLabel i i)))
  have hi : gridIndex i i = 0 := by
    change 0 + a * 0 = 0
    simp
  rw [gridB_apply, gridAt, hi, gridEntry] at ht
  exact (div_eq_zero_iff.mp ht).resolve_right (Real.sqrt_pos.2 (by norm_num)).ne'

theorem gridH_injective : Function.Injective (@gridH a) := by
  intro u v h
  funext p
  rcases p with p | p
  · induction p using Sym2.ind with
    | _ i j => exact congrFun (congrFun h (.inl i)) (.inl j)
  · induction p using Sym2.ind with
    | _ i j => exact congrFun (congrFun h (.inr i)) (.inr j)

theorem gridH_zero_forces_coordinates {u : HCoord a → ℝ} (h : gridH u = 0) : u = 0 := by
  apply gridH_injective
  rw [h]
  ext i j
  cases i <;> cases j <;> rfl

theorem pencilOrigH_no_ray (ha : 0 < a) (x : OrigCoord a → ℝ)
    (hp : (pencilOrigH 0 x).PosSemidef) : x = 0 := by
  simp only [pencilOrigH, zero_mul, add_zero, zero_add, zero_sub, zero_smul] at hp
  obtain ⟨hv, hw, hY, hX⟩ := no_ray_cost_blocks hp
  have hx : 2 * x (.inl 0) = 0 := gridX_zero_forces_x ha hX
  have hz := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  funext p
  rcases p with i | j
  · fin_cases i
    · exact hz
    · exact hv
    · exact hw
  · exact congrFun (gridH_zero_forces_coordinates hY) j

theorem pencilIntH_no_ray (ha : 0 < a) (x : IntCoord a → ℝ)
    (hp : (pencilIntH 0 x).PosSemidef) : x = 0 := by
  simp only [pencilIntH, mul_zero, zero_add, zero_sub, zero_smul] at hp
  have hc : 2 < Fintype.card (GridIdx a) := by
    simp only [GridIdx, RightIdx, LeftIdx, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨hY, hU⟩ := no_ray_single_block hc hp
  have hX := (smul_eq_zero.mp hU).resolve_left (Real.sqrt_pos.2 (by norm_num)).ne'
  funext p
  rcases p with ⟨⟩ | j
  · exact gridX_zero_forces_x ha hX
  · exact congrFun (gridH_zero_forces_coordinates hY) j

end Fawzi.A
