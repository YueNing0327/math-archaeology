import Fawzi.ASupport
import Fawzi.ACompact
import Fawzi.AGridCost

/-! # A: the unique northern point of (3), and its local coordinates -/

noncomputable section
namespace Fawzi.A
open Matrix Filter Topology
variable {a : ℕ}

def eOrig (a : ℕ) : OrigCoord a → ℝ := Pi.single (.inl 0) 1
def fOrig (a : ℕ) : OrigCoord a → ℝ := Pi.single (.inl 1) 1

theorem dot_eOrig (y : OrigCoord a → ℝ) : dotProduct (eOrig a) y = y (.inl 0) := by
  rw [eOrig, single_dotProduct, one_mul]

theorem dot_fOrig (y : OrigCoord a → ℝ) : dotProduct (fOrig a) y = y (.inl 1) := by
  rw [fOrig, single_dotProduct, one_mul]

def origY (y : OrigCoord a → ℝ) : Matrix (GridIdx a) (GridIdx a) ℝ :=
  gridH (y ∘ Sum.inr) + gridShift a • 1

def origLambda (y : OrigCoord a → ℝ) : ℝ := (1 + (y (.inl 1) + 31/33)) / 2

theorem mem_orig_lmi {y : OrigCoord a → ℝ} (hy : y ∈ setOrig a) :
    (gridLMI (origLambda y) (2 * y (.inl 0)) (8 * (1 - (y (.inl 1) + 31/33)))
      (origY y) (y (.inl 2) + gridShift a)).PosSemidef := by
  change (pencilOrig y).PosSemidef at hy
  simpa only [pencilOrig, pencilOrigH, origLambda, origY, one_mul] using hy

theorem orig_top (ha : 0 < a) {y : OrigCoord a → ℝ} (hy : y ∈ setOrig a)
    (htop : 1 - 31/33 ≤ y (.inl 1)) :
    y (.inl 0) = 0 ∧ y (.inl 1) = 1 - 31/33 ∧
      y (.inl 2) + gridShift a = 0 ∧ origY y = 0 := by
  have hp := mem_orig_lmi hy
  have hm : (fromBlocks (origLambda y • 1 + origY y) (gridX false (2*y (.inl 0)) (origY y))
      (gridX false (2*y (.inl 0)) (origY y)) (origY y)).PosSemidef := hp.submatrix Sum.inl
  have hw : 0 ≤ y (.inl 2) + gridShift a := hp.diag_nonneg (i := .inr (.inl (.inr ())))
  have hcost : 0 ≤ 8 * (1 - (y (.inl 1) + 31/33)) - (origY y).trace / 2 -
      (y (.inl 2) + gridShift a) := hp.diag_nonneg (i := .inr (.inr (.inl ())))
  have ht := (show (origY y).PosSemidef from hm.submatrix Sum.inr).trace_nonneg
  obtain ⟨hY, hX⟩ := bottom_zero hm (by linarith)
  have hx := gridX_zero_forces_x ha hX
  exact ⟨by linarith, by linarith, by linarith, hY⟩

theorem orig_top_unique (ha : 0 < a) {z y : OrigCoord a → ℝ} (hz : z ∈ setOrig a)
    (hzv : z (.inl 1) = 1 - 31/33) (hy : y ∈ setOrig a) (hne : y ≠ z) :
    y (.inl 1) < z (.inl 1) := by
  by_contra! hv
  obtain ⟨hyx, hyv, hyw, hyY⟩ := orig_top ha hy (hzv.ge.trans hv)
  obtain ⟨hzx, _, hzw, hzY⟩ := orig_top ha hz hzv.ge
  have hH : y ∘ Sum.inr = z ∘ Sum.inr :=
    gridH_injective (add_right_cancel (hyY.trans hzY.symm))
  apply hne
  funext i
  rcases i with i | i
  · fin_cases i
    · exact hyx.trans hzx.symm
    · exact hyv.trans hzv.symm
    · exact add_right_cancel (hyw.trans hzw.symm)
  · exact congrFun hH i

theorem origY_continuous (a : ℕ) : Continuous (@origY a) := by
  apply Continuous.add _ continuous_const
  refine continuous_matrix ?_
  intro i j
  cases i <;> cases j
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply _

theorem orig_lambda_continuous (a : ℕ) : Continuous (@origLambda a) := by
  unfold origLambda
  fun_prop

theorem orig_chart_limit {z : OrigCoord a → ℝ} (hzx : z (.inl 0) = 0)
    (hzv : z (.inl 1) = 1 - 31/33) (hzY : origY z = 0) :
    Tendsto (fun y : OrigCoord a → ℝ => (chartX 4 (31/33) (y (.inl 0)) (y (.inl 1)),
      (origLambda y)⁻¹ • origY y)) (𝓝 z) (𝓝 0) := by
  have hd : origLambda z = 1 := by rw [origLambda, hzv]; norm_num
  have hx : ContinuousAt (fun y : OrigCoord a → ℝ =>
      chartX 4 (31/33) (y (.inl 0)) (y (.inl 1))) z := by
    unfold chartX
    fun_prop (disch := rw [hzv]; norm_num)
  have hY := ((orig_lambda_continuous a).continuousAt.inv₀
    (by rw [hd]; norm_num : origLambda z ≠ 0)).smul (origY_continuous a).continuousAt
  have hlim := hx.tendsto.prodMk_nhds hY.tendsto
  have hzero : (chartX 4 (31/33) (z (.inl 0)) (z (.inl 1)), ((@origLambda a)⁻¹ • (@origY a)) z) = 0 := by
    simp [chartX, hzx, hzY]
  rw [hzero] at hlim
  exact hlim

theorem orig_gridCost_limit (ha : 0 < a)
    {φ : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ} (hlim : Tendsto φ (𝓝 0) (𝓝 0)) (c : ℝ) :
    Tendsto (gridCost c ∘ φ) (𝓝 0) (𝓝 0) := by
  let i : Fin a := ⟨a - 1, by omega⟩
  have he : gridCost (a := a) c = fun Y =>
      Y.trace / 2 + c * (Y (.inl (.inl i)) (.inl (.inr i)))^2 := by
    funext Y
    rw [gridCost, gridLast_eq ha]
    rfl
  have hc : Continuous (gridCost (a := a) c) := by
    rw [he]
    fun_prop
  have hzero : gridCost (a := a) c 0 = 0 := by simp [he]
  have h := (hc.tendsto 0).comp hlim
  rw [hzero] at h
  exact h

end Fawzi.A
