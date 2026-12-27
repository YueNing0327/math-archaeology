import Fawzi.AMinimum
import Fawzi.AGridTail
import Fawzi.ACostBlocks

/-! The zero-residual solution determines the actual minimum value near x = 0,
even when competitors are not assumed to lie in the local inverse chart. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Fawzi.A

variable {a : ℕ}

/-- Trace coercivity excludes all cheaper points outside a fixed neighbourhood. -/
theorem exclude_distant_competitors {c : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ}
    (hg : Tendsto g (𝓝 0) (𝓝 0)) {P : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ → Prop}
    (hpsd : ∀ x Y, P x Y → Y.PosSemidef)
    (hmin : ∀ᶠ p : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ in 𝓝 0,
      P p.1 p.2 → g p.1 ≤ gridCost c p.2) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∀ Y, P x Y → g x ≤ gridCost c Y := by
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  have h1 : ∀ᶠ x in 𝓝 (0:ℝ), ‖x‖ < δ :=
    (tendsto_id.norm.eventually (gt_mem_nhds (by simpa using hδ : ‖(0:ℝ)‖ < δ)))
  have h2 : ∀ᶠ x in 𝓝 (0:ℝ), g x < δ / 2 :=
    hg.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [h1, h2] with x hx hgx
  intro Y hy
  by_contra! h
  have hn := norm_le_trace_psd (hpsd _ _ hy)
  have hsmall : ‖Y‖ < δ := by
    unfold gridCost at h
    linarith [mul_nonneg hc (sq_nonneg (gridLast Y.toBlocks₁₁.toBlocks₁₂))]
  have hb : (x, Y) ∈ Metric.ball (0 : ℝ × Matrix (GridIdx a) (GridIdx a) ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
    exact max_lt hx hsmall
  exact not_lt.mpr (he (x,Y) hb hy) h

theorem gridCost_tendsto_zero {φ : ℝ → Matrix (GridIdx a) (GridIdx a) ℝ}
    (ht : Tendsto φ (𝓝 0) (𝓝 0)) (c : ℝ) :
    Tendsto (fun x => gridCost c (φ x)) (𝓝 0) (𝓝 0) := by
  have h := (trace_square_strictFDerivAt (gridTerminalLinear a).toContinuousLinearMap c).continuousAt
  have h' := h.tendsto.comp ht
  simpa only [Function.comp_def, trace_zero, zero_div, map_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] using! h'

/-- The minimum over the entire slice of (2), not merely over the exhibited arc,
has the order and leading coefficient claimed in (5). -/
theorem original_value_expansion (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 0, IsLeast {u | ∃ y : HCoord a → ℝ, ∃ w : ℝ,
        (gridLMI 1 x u (gridH y) w).PosSemidef} (g x)) ∧
      ((fun x => x ^ 2 - g x - 3 * (x / 2) ^ (2 ^ (a * a + 1)))
        =o[𝓝 0] (fun x : ℝ => |x| ^ (2 ^ (a * a + 1)))) := by
  obtain ⟨φ, _, ht, hz, hm⟩ := grid_minimum a false (1/4)
  let g := fun x => gridCost (1/4) (φ x)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := gridCost_tendsto_zero ht _
  have hlim := (grid_zero_cost ha (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (integral := false) ht (hz.mono fun _ h => h.1)).2
  have hm' := exclude_distant_competitors (by norm_num : (0:ℝ) ≤ 1/4) hg
    (P := fun x Y => (fromBlocks (1 + Y) (gridX false x Y) (gridX false x Y) Y).PosSemidef)
    (fun _ _ h => h.submatrix Sum.inr) hm
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hz, hm', hg.eventually (gt_mem_nhds zero_lt_one)] with x hx hmin hsmall
    have hc : g x = (φ x).trace / 2 + gridLast (φ x).toBlocks₁₁.toBlocks₁₂ ^ 2 / 4 := by
      unfold g gridCost
      ring
    constructor
    · obtain ⟨y, hy⟩ := gridH_exists hx.2.1 hx.2.2.1 hx.2.2.2.1
      refine ⟨y, gridLast (φ x).toBlocks₁₁.toBlocks₁₂ ^ 2 / 4, ?_⟩
      rw [hy, gridLMI_one_iff]
      exact ⟨hx.2.2.2.2, le_rfl, hc.ge, hsmall.le⟩
    · rintro u ⟨y, w, hy⟩
      obtain ⟨hY, hw, hu, _⟩ := gridLMI_one_iff.mp hy
      refine (hmin _ hY).trans ?_
      unfold gridCost
      linarith
  · rw [show (3 : ℝ) = 4 * (1 - 1/4) by norm_num]
    exact hlim




/-- The local integer chart only uses the first matrix block. It also achieves
a true slice minimum (there is no cap and no extra square). -/
theorem integer_value_expansion (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 0, IsLeast {u | ∃ y : HCoord a → ℝ,
        let Y := gridH y
        let X := gridX true x Y
        (fromBlocks (1 + Y) X X Y).PosSemidef ∧ u = Y.trace / 2} (g x)) ∧
      ((fun x => x ^ 2 - g x - 4 * (x / 2) ^ (2 ^ (a * a + 1)))
        =o[𝓝 0] (fun x : ℝ => |x| ^ (2 ^ (a * a + 1)))) := by
  obtain ⟨φ, _, ht, hz, hm⟩ := grid_minimum a true 0
  let g := fun x => gridCost 0 (φ x)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := gridCost_tendsto_zero ht _
  have hlim := (grid_zero_cost ha (le_refl (0:ℝ)) zero_lt_one
    (integral := true) ht (hz.mono fun _ h => h.1)).2
  have hm' := exclude_distant_competitors (le_refl (0:ℝ)) hg
    (P := fun x Y => (fromBlocks (1 + Y) (gridX true x Y) (gridX true x Y) Y).PosSemidef)
    (fun _ _ h => h.submatrix Sum.inr) hm
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hz, hm'] with x hx hmin
    constructor
    · obtain ⟨y, hy⟩ := gridH_exists hx.2.1 hx.2.2.1 hx.2.2.2.1
      refine ⟨y, ?_⟩
      rw [hy]
      exact ⟨hx.2.2.2.2, by simp [g, gridCost]⟩
    · rintro u ⟨y, h⟩
      have hu := hmin _ h.1
      rw [h.2]
      simpa only [gridCost, zero_mul, add_zero] using hu
  · simpa only [sub_zero, mul_one] using hlim

end Fawzi.A
