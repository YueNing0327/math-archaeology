import Fawzi.AChartNorth
import Fawzi.APencil
import Fawzi.ACostBlocks

/-! # A: transport local Schur optimality to the actual 12a+2 body

The displayed coordinates and translated matrix coordinates have the
same positive scaling. Near the pole we divide by it to compare costs;
for the lower witness we multiply a complete feasible unit pencil by it.
-/

noncomputable section
namespace Fawzi.A
open Matrix Filter Topology

variable {a : ℕ} {Y : Matrix (GridIdx a) (GridIdx a) ℝ}

/-- A feasible unit-cost pencil gives a feasible point of (3), including
the translated symmetric coordinates. -/
theorem orig_lift {x u w : ℝ} (hs : Y.IsSymm)
    (h12 : Y.toBlocks₁₂ = 0) (h21 : Y.toBlocks₂₁ = 0) (hu : 0 ≤ u)
    (hp : (gridLMI 1 x u Y w).PosSemidef) :
    ∃ y ∈ setOrig a, y (.inl 0) = 2 * 4 * x / (4^2 + u) ∧
      y (.inl 1) = (4^2-u) / (4^2+u) - 31/33 := by
  obtain ⟨p, hpY⟩ := gridH_exists hs h12 h21
  obtain ⟨q, hqY⟩ := gridH_exists (Y := (1 : Matrix (GridIdx a) (GridIdx a) ℝ)) isSymm_one
    (by ext; simp [toBlocks₁₂])
    (by ext; simp [toBlocks₂₁])
  let l := 4^2 / (4^2 + u)
  let X := 2 * 4 * x / (4^2 + u)
  let V := (4^2-u) / (4^2+u) - 31/33
  let y : OrigCoord a → ℝ :=
    Sum.elim ![X, V, l * w - gridShift a] (l • p + (-gridShift a) • q)
  have hY : origY y = l • Y := by
    change gridH (l • p + (-gridShift a) • q) + gridShift a • 1 = _
    rw [gridH_add, gridH_smul, gridH_smul, hpY, hqY, neg_smul, add_assoc,
      neg_add_cancel, add_zero]
  have hd : 0 < 4^2 + u := by positivity
  have hl : 0 < l := div_pos (by norm_num) hd
  have hl' : (1 + (V + 31/33)) / 2 = l * 1 := by
    unfold V l
    field_simp
    ring
  have hx : 2*X = l*x := by unfold X l; ring
  have hv : 8 * (1 - (V + 31/33)) = l*u := by
    unfold V l
    field_simp
    ring
  refine ⟨y, ?_, rfl, rfl⟩
  change (pencilOrigH 1 y).PosSemidef
  simp only [pencilOrigH, one_mul]
  change (gridLMI ((1 + (V + 31/33)) / 2) (2 * X) (8 * (1 - (V + 31/33)))
    (origY y) (l * w - gridShift a + gridShift a)).PosSemidef
  rw [hl', hx, hv, hY, sub_add_cancel, gridLMI_smul]
  exact hp.smul hl.le

/-- Whenever the scale is positive, the normalized matrix is feasible and
pays at least the two required cost terms. -/
theorem orig_normalize {y : OrigCoord a → ℝ} (hy : y ∈ setOrig a)
    (hl : 0 < origLambda y) :
    let x := chartX 4 (31/33) (y (.inl 0)) (y (.inl 1))
    let W := (origLambda y)⁻¹ • origY y
    (fromBlocks (1 + W) (gridX false x W) (gridX false x W) W).PosSemidef ∧
      gridCost (1/4) W ≤ chartU 4 (31/33) (y (.inl 1)) := by
  have hp := (mem_orig_lmi hy).smul (inv_nonneg.mpr hl.le)
  rw [← gridLMI_smul, inv_mul_cancel₀ hl.ne'] at hp
  have hx : (origLambda y)⁻¹ * (2 * y (.inl 0)) =
      chartX 4 (31/33) (y (.inl 0)) (y (.inl 1)) := by
    unfold origLambda chartX
    rw [inv_div]
    ring
  have hu : (origLambda y)⁻¹ * (8 * (1 - (y (.inl 1) + 31/33))) =
      chartU 4 (31/33) (y (.inl 1)) := by
    unfold origLambda chartU
    rw [inv_div]
    ring
  rw [hx, hu, gridLMI_one_iff] at hp
  refine ⟨hp.1, ?_⟩
  dsimp only [gridCost]
  linarith only [hp.2.1, hp.2.2.1]

/-- Apply the lift at any point on the candidate graph whose cost is at most one. -/
theorem orig_lift_cost {x : ℝ} (hs : Y.IsSymm)
    (h12 : Y.toBlocks₁₂ = 0) (h21 : Y.toBlocks₂₁ = 0)
    (hp : (fromBlocks (1 + Y) (gridX false x Y) (gridX false x Y) Y).PosSemidef)
    (hcap : gridCost (1/4) Y ≤ 1) :
    0 ≤ gridCost (1/4) Y ∧ ∃ y ∈ setOrig a,
      y (.inl 0) = 2 * 4 * x / (4^2 + gridCost (1/4) Y) ∧
      y (.inl 1) = (4^2-gridCost (1/4) Y) / (4^2+gridCost (1/4) Y) - 31/33 := by
  have ht := (show Y.PosSemidef from hp.submatrix Sum.inr).trace_nonneg
  have h0 : 0 ≤ gridCost (1/4) Y := by unfold gridCost; positivity
  refine ⟨h0, orig_lift (w := gridLast Y.toBlocks₁₁.toBlocks₁₂ ^ 2 / 4)
    hs h12 h21 h0 (gridLMI_one_iff.mpr ⟨hp, le_rfl, ?_, hcap⟩)⟩
  unfold gridCost
  linarith

/-- The neighbourhood conclusions of grid_minimum at κ=1/4 suffice.
A cheaper distant candidate is not excluded by assumption: compactness
and uniqueness at the pole localize the maximizers later. -/
theorem contactChart_orig (ha : 0 < a) {φ : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (hφ0 : φ 0 = 0) (hlim : Tendsto φ (𝓝 0) (𝓝 0))
    (hschur : ∀ᶠ x in 𝓝 (0 : ℝ),
      let Y := φ x
      let X := gridX false x Y
      Y = X * (1 + Y)⁻¹ * X ∧ Y.IsSymm ∧ Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧
        (fromBlocks (1 + Y) X X Y).PosSemidef)
    (hoptimal : ∀ᶠ p : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ in 𝓝 0,
      let Y := p.2
      let X := gridX false p.1 Y
      (fromBlocks (1 + Y) X X Y).PosSemidef → gridCost (1/4) (φ p.1) ≤ gridCost (1/4) Y) :
    ∃ z, ContactChart (setOrig a) (dotProduct (eOrig a)) (dotProduct (fOrig a))
      4 (31/33) (gridCost (1/4) ∘ φ) z := by
  have hcap : ∀ᶠ x in 𝓝 (0 : ℝ), gridCost (1/4) (φ x) ≤ 1 :=
    ((orig_gridCost_limit ha hlim (1/4)).eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono
      fun _ h => h.le
  have hfeas : ∀ᶠ x in 𝓝 (0 : ℝ),
      0 ≤ gridCost (1/4) (φ x) ∧ ∃ y ∈ setOrig a,
      y (.inl 0) = 2 * 4 * x / (4^2 + gridCost (1/4) (φ x)) ∧
      y (.inl 1) = (4^2-gridCost (1/4) (φ x)) / (4^2+gridCost (1/4) (φ x)) - 31/33 := by
    filter_upwards [hschur, hcap] with x hx h1
    exact orig_lift_cost hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2 h1
  obtain ⟨z, hz, hzx, hzv⟩ := hfeas.self_of_nhds.2
  have hzero : gridCost (1/4) (φ 0) = 0 := by
    rw [hφ0, gridCost, gridLast_eq ha]
    simp [toBlocks₁₁, toBlocks₁₂]
  rw [hzero] at hzx hzv
  have hz0 : z (.inl 0) = 0 := by simpa using hzx
  have hz1 : z (.inl 1) = 1 - 31/33 := by norm_num at hzv ⊢; exact hzv
  have hzY := (orig_top ha hz hz1.ge).2.2.2
  refine ⟨z, hz, (dot_eOrig z).trans hz0, (dot_fOrig z).trans hz1, ?_, ?_, ?_⟩
  · intro y hy hne
    rw [dot_fOrig, dot_fOrig]
    exact orig_top_unique ha hz hz1 hy hne
  · simpa only [Function.comp_apply, dot_eOrig, dot_fOrig] using hfeas
  · have hl : ∀ᶠ y in 𝓝 z, 0 < origLambda y :=
      continuousAt_const.eventually_lt (orig_lambda_continuous a).continuousAt
        (by rw [origLambda, hz1]; norm_num)
    filter_upwards [(orig_chart_limit hz0 hz1 hzY).eventually hoptimal, hl] with y hop hly hy
    obtain ⟨hm, hu⟩ := orig_normalize hy hly
    rw [dot_eOrig, dot_fOrig]
    exact (hop hm).trans hu

end Fawzi.A
