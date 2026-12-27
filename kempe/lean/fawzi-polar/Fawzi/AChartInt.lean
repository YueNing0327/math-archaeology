import Fawzi.ACompact
import Fawzi.APencil
import Fawzi.ASupport
import Fawzi.AGridCost
import Mathlib.Topology.Instances.Matrix

/-! The integer one-block variant, §7. Work with Y = I + H and the unscaled
λ = N - tr(Y)/2. Its positivity is used only in a neighbourhood of the
north pole, never asserted globally. -/

noncomputable section
namespace Fawzi.A
open Matrix Filter Topology

private theorem rescale_first {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B Y : Matrix κ κ ℝ} (h : (fromBlocks A B B Y).PosSemidef) (s : ℝ) :
    (fromBlocks ((s*s) • A) (s • B) (s • B) Y).PosSemidef := by
  let D := fromBlocks (s • (1 : Matrix κ κ ℝ)) 0 0 (1 : Matrix κ κ ℝ)
  simpa only [D, fromBlocks_conjTranspose, conjTranspose_smul, star_trivial, conjTranspose_one,
    conjTranspose_zero, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    smul_smul] using h.conjTranspose_mul_mul_same D

private theorem rescale_sqrt_two {κ : Type} [Fintype κ] [DecidableEq κ]
    (A B Y : Matrix κ κ ℝ) :
    (fromBlocks ((2:ℝ) • A) ((√2:ℝ) • B) ((√2:ℝ) • B) Y).PosSemidef ↔
      (fromBlocks A B B Y).PosSemidef := by
  have h : (√2:ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : (√2:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  constructor
  · intro hp
    have he : ((√2:ℝ)⁻¹ * (√2)⁻¹) * 2 = 1 := by
      rw [← mul_inv, h, inv_mul_cancel₀ (by norm_num)]
    simpa only [smul_smul, he, inv_mul_cancel₀ hn, one_smul] using
      rescale_first hp ((√2:ℝ)⁻¹)
  · intro hp
    simpa only [h] using rescale_first hp (√2:ℝ)

variable {a : ℕ}

private theorem int_N_pos (ha : 0 < a) : 0 < gridN a := by
  unfold gridN
  exact_mod_cast (show 0 < 6 * a - 1 by omega)

private theorem trace_grid_one :
    (1 : Matrix (GridIdx a) (GridIdx a) ℝ).trace = gridN a := by
  rw [trace_one, gridN]
  congr 1
  simp only [GridIdx, RightIdx, LeftIdx, Fintype.card_sum, Fintype.card_fin]
  omega

/-- First projected coordinate: 2ξ/N. -/
def eInt (a : ℕ) : IntCoord a → ℝ := Pi.single (.inl ()) (2/gridN a)

private def intDiagonal : GridIdx a → IntCoord a
  | .inl i => .inr (.inl s(i,i))
  | .inr i => .inr (.inr s(i,i))

/-- Second projected coordinate: −tr(H)/N. -/
def fInt (a : ℕ) : IntCoord a → ℝ :=
  ∑ i : GridIdx a, Pi.single (intDiagonal i) (-1/gridN a)

private def intY (y : IntCoord a → ℝ) : Matrix (GridIdx a) (GridIdx a) ℝ :=
  1 + gridH (y ∘ Sum.inr)

private def intLambda (y : IntCoord a → ℝ) : ℝ := gridN a - (intY y).trace / 2

private theorem intY_trace (y : IntCoord a → ℝ) :
    (intY y).trace = gridN a + (gridH (y ∘ Sum.inr)).trace := by
  rw [intY, trace_add, trace_grid_one]

private theorem intY_cont : Continuous (@intY a) := by
  apply continuous_const.add
  apply continuous_matrix
  intro i j
  cases i <;> cases j
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply _

private theorem eInt_dot (y : IntCoord a → ℝ) :
    dotProduct (eInt a) y = 2 * y (.inl ()) / gridN a := by
  rw [eInt, single_dotProduct]
  ring

private theorem fInt_dot (ha : 0 < a) (y : IntCoord a → ℝ) :
    dotProduct (fInt a) y = 1 - (intY y).trace / gridN a := by
  have h : ∑ i : GridIdx a, y (intDiagonal i) = (gridH (y ∘ Sum.inr)).trace := by
    refine Finset.sum_congr rfl ?_
    intro i _
    cases i <;> rfl
  rw [fInt, sum_dotProduct, intY_trace, ← h]
  simp only [single_dotProduct, ← Finset.mul_sum]
  have hn := int_N_pos ha
  field_simp
  ring

/-- Exact congruence to the unscaled λ-pencil, including where λ is nonpositive. -/
private theorem mem_int_iff (y : IntCoord a → ℝ) :
    y ∈ setInt a ↔
      (fromBlocks (intLambda y • 1 + intY y) (gridX true (y (.inl ())) (intY y))
        (gridX true (y (.inl ())) (intY y)) (intY y)).PosSemidef := by
  have he : 2 * intLambda y = gridN a - (gridH (y ∘ Sum.inr)).trace := by
    rw [intLambda, intY_trace]
    ring
  rw [← rescale_sqrt_two, smul_add, smul_smul, he]
  simp only [setInt, Set.mem_ofPred_eq, pencilInt, pencilIntH, one_smul, mul_one, intY]

private theorem int_bottom_zero (ha : 0 < a) {y : IntCoord a → ℝ}
    (hy : y ∈ setInt a) (h : (intY y).trace = 0) :
    intY y = 0 ∧ y (.inl ()) = 0 := by
  obtain ⟨hy', hx⟩ := bottom_zero ((mem_int_iff y).mp hy) h
  exact ⟨hy', gridX_zero_forces_x ha hx⟩

private theorem int_strict (ha : 0 < a) {z : IntCoord a → ℝ}
    (hz : z ∈ setInt a) (hv : dotProduct (fInt a) z = 1)
    (y : IntCoord a → ℝ) (hy : y ∈ setInt a) (hne : y ≠ z) :
    dotProduct (fInt a) y < dotProduct (fInt a) z := by
  have hn := int_N_pos ha
  rw [hv, fInt_dot ha]
  apply sub_lt_self
  apply div_pos _ hn
  have hY : (intY y).PosSemidef := ((mem_int_iff y).mp hy).submatrix Sum.inr
  refine lt_of_le_of_ne hY.trace_nonneg ?_
  intro h
  rw [fInt_dot ha] at hv
  obtain ⟨hyY, hyx⟩ := int_bottom_zero ha hy h.symm
  have ht : (intY z).trace / gridN a = 0 := by linarith only [hv]
  obtain ⟨hzY, hzx⟩ := int_bottom_zero ha hz ((div_eq_zero_iff.mp ht).resolve_right hn.ne')
  have hH : y ∘ Sum.inr = z ∘ Sum.inr :=
    gridH_injective (add_left_cancel (hyY.trans hzY.symm))
  apply hne
  funext i
  rcases i with ⟨⟩ | j
  · exact hyx.trans hzx.symm
  · exact congrFun hH j

private theorem normalized_int_iff (y : IntCoord a → ℝ) (x l : ℝ)
    (Y : Matrix (GridIdx a) (GridIdx a) ℝ) (hl : 0 < l)
    (hl' : intLambda y = l) (hx : y (.inl ()) = l * x) (hy : intY y = l • Y) :
    y ∈ setInt a ↔ (fromBlocks (1 + Y) (gridX true x Y) (gridX true x Y) Y).PosSemidef := by
  rw [mem_int_iff, hl', hx, hy, gridX_smul, ← smul_add, ← fromBlocks_smul]
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using h.smul (inv_pos.mpr hl).le
  · exact fun h => h.smul hl.le

private theorem make_int_point (x l : ℝ) {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hs : Y.IsSymm) (h12 : Y.toBlocks₁₂ = 0) (h21 : Y.toBlocks₂₁ = 0) :
    ∃ y : IntCoord a → ℝ, y (.inl ()) = l * x ∧ intY y = l • Y := by
  have hm : (l • Y - 1).IsSymm := (hs.smul l).sub isSymm_one
  have h12' : (l • Y - 1).toBlocks₁₂ = 0 := by
    ext i j
    have hij : Y (.inl i) (.inr j) = 0 := congrFun (congrFun h12 i) j
    simp [toBlocks₁₂, hij]
  have h21' : (l • Y - 1).toBlocks₂₁ = 0 := by
    ext i j
    have hij : Y (.inr i) (.inl j) = 0 := congrFun (congrFun h21 i) j
    simp [toBlocks₂₁, hij]
  obtain ⟨h, hh⟩ := gridH_exists hm h12' h21'
  refine ⟨Sum.elim (fun _ => l*x) h, rfl, ?_⟩
  change 1 + gridH h = l • Y
  rw [hh, add_sub_cancel]

private theorem int_feasible (ha : 0 < a) {x : ℝ} {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hs : Y.IsSymm) (h12 : Y.toBlocks₁₂ = 0) (h21 : Y.toBlocks₂₁ = 0)
    (hp : (fromBlocks (1 + Y) (gridX true x Y) (gridX true x Y) Y).PosSemidef) :
    0 ≤ gridCost 0 Y ∧ ∃ y ∈ setInt a,
      dotProduct (eInt a) y = 2 * 1 * x / (1 ^ 2 + gridCost 0 Y) ∧
      dotProduct (fInt a) y = (1 ^ 2 - gridCost 0 Y) / (1 ^ 2 + gridCost 0 Y) - 0 := by
  have hY : Y.PosSemidef := hp.submatrix Sum.inr
  have hn := int_N_pos ha
  have hg : gridCost 0 Y = Y.trace / 2 := by simp only [gridCost, zero_mul, add_zero]
  have hd : 0 < 1 + Y.trace / 2 := by linarith [hY.trace_nonneg]
  have hd2 : 0 < 2 + Y.trace := by linarith only [hd]
  let l := gridN a / (1 + Y.trace / 2)
  have hl : 0 < l := div_pos hn hd
  obtain ⟨y, hx, hy⟩ := make_int_point x l hs h12 h21
  have hscale : intLambda y = l := by
    rw [intLambda, hy, trace_smul, smul_eq_mul]
    unfold l
    field_simp
    ring
  refine ⟨by rw [hg]; linarith [hY.trace_nonneg], y,
    (normalized_int_iff y x l Y hl hscale hx hy).mpr hp, ?_, ?_⟩
  · rw [eInt_dot, hx, hg, one_pow]
    unfold l
    field_simp
  · rw [fInt_dot ha, hy, trace_smul, smul_eq_mul, hg, one_pow]
    unfold l
    field_simp
    ring

private def intBack (y : IntCoord a → ℝ) : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ :=
  ((intLambda y)⁻¹ * y (.inl ()), (intLambda y)⁻¹ • intY y)

private theorem int_back_chart (ha : 0 < a) (y : IntCoord a → ℝ) (hl : 0 < intLambda y) :
    chartX 1 0 (dotProduct (eInt a) y) (dotProduct (fInt a) y) = (intBack y).1 ∧
    chartU 1 0 (dotProduct (fInt a) y) = gridCost 0 (intBack y).2 := by
  have hn := int_N_pos ha
  have hd : 1 + (1 - (intY y).trace / gridN a + 0) = 2 * intLambda y / gridN a := by
    rw [intLambda]
    field_simp
    ring
  rw [eInt_dot, fInt_dot ha, chartX, chartU, hd]
  simp only [intBack, gridCost, trace_smul, smul_eq_mul, zero_mul, add_zero, one_pow]
  constructor <;> field_simp
  ring

private theorem int_back_cont (ha : 0 < a) {z : IntCoord a → ℝ} (hz : z ∈ setInt a)
    (hv : dotProduct (fInt a) z = 1) :
    Tendsto intBack (𝓝 z) (𝓝 0) ∧ ∀ᶠ y in 𝓝 z, 0 < intLambda y := by
  have hn := int_N_pos ha
  rw [fInt_dot ha] at hv
  have ht : (intY z).trace / gridN a = 0 := by linarith only [hv]
  obtain ⟨hY, hx⟩ := int_bottom_zero ha hz ((div_eq_zero_iff.mp ht).resolve_right hn.ne')
  have hl : 0 < intLambda z := by simpa [intLambda, hY] using hn
  have hc : Continuous (@intLambda a) :=
    continuous_const.sub (intY_cont.matrix_trace.div_const _)
  have hi := hc.continuousAt.inv₀ hl.ne'
  have hb : ContinuousAt intBack z :=
    (hi.mul (continuous_apply _).continuousAt).prodMk_nhds (hi.smul intY_cont.continuousAt)
  have hz0 : intBack z = 0 := by simp [intBack, hx, hY]
  exact ⟨hz0 ▸ hb.tendsto, continuousAt_const.eventually_lt hc.continuousAt hl⟩

/-- The normalized branch gives a ContactChart on the full integer body.
The comparison is local because the scaling can fail to be positive elsewhere. -/
theorem contactChart_int (ha : 0 < a)
    {φ : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (hφ0 : φ 0 = 0) (_hlim : Tendsto φ (𝓝 0) (𝓝 0))
    (hschur : ∀ᶠ x in 𝓝 (0 : ℝ), let Y := φ x
      let X := gridX true x Y
      Y = X * (1 + Y)⁻¹ * X ∧ Y.IsSymm ∧ Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧
        (fromBlocks (1 + Y) X X Y).PosSemidef)
    (hoptimal : ∀ᶠ p : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ in 𝓝 0, let Y := p.2
      let X := gridX true p.1 Y
      (fromBlocks (1 + Y) X X Y).PosSemidef → gridCost 0 (φ p.1) ≤ gridCost 0 Y) :
    ∃ z, ContactChart (setInt a) (dotProduct (eInt a)) (dotProduct (fInt a))
      1 0 (gridCost 0 ∘ φ) z := by
  have hfeas : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ gridCost 0 (φ x) ∧ ∃ y ∈ setInt a,
      dotProduct (eInt a) y = 2 * 1 * x / (1 ^ 2 + gridCost 0 (φ x)) ∧
      dotProduct (fInt a) y = (1 ^ 2 - gridCost 0 (φ x)) / (1 ^ 2 + gridCost 0 (φ x)) - 0 := by
    filter_upwards [hschur] with x hx
    obtain ⟨_, hs, h12, h21, hp⟩ := hx
    exact int_feasible ha hs h12 h21 hp
  obtain ⟨_, z, hz, he, hf⟩ := hfeas.self_of_nhds
  simp only [hφ0, gridCost, trace_zero, zero_div, zero_mul, add_zero, mul_zero, one_pow,
    sub_zero, div_one] at he hf
  refine ⟨z, hz, he, by rwa [sub_zero], int_strict ha hz hf, hfeas, ?_⟩
  obtain ⟨ht, hl⟩ := int_back_cont ha hz hf
  filter_upwards [ht.eventually hoptimal, hl] with y hop hpos hy
  obtain ⟨hc, hu⟩ := int_back_chart ha y hpos
  rw [hc, hu]
  apply hop
  refine (normalized_int_iff y (intBack y).1 _ (intBack y).2 hpos rfl ?_ ?_).mp hy
  · exact (mul_inv_cancel_left₀ hpos.ne' _).symm
  · simp only [intBack, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end Fawzi.A
