import JointEntropy.FaceFormula
import JointEntropy.MollifyBound
import JointEntropy.Kernel
import JointEntropy.Cutoff

/-! Transfer from compactly supported test functions to all regions of
finite volume and finite perimeter, including unbounded regions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p C : ℝ}

/-- The perturbation term is proportional to ε, with no uniform bound
on the first moment of E needed as the radius goes to zero. -/
private theorem radius_limit (ha : 0 ≤ a) (hp : 1 ≤ p) (E : Region n) (hE : E.FiniteMoment)
    (h : ∀ ε : ℝ, 0 < ε →
      C * volume.real E.carrier ≤
        ∑ i, ((∫ x, weight a p i x ∂(E.derivative i).totalVariation) +
          ε * (∑ j, a i j)^(1/p) * (E.derivative i).totalVariation.real univ)) :
    C * volume.real E.carrier ≤ (perimeter a p E).toReal := by
  let F := fun ε : ℝ => ∑ i, ((∫ x, weight a p i x ∂(E.derivative i).totalVariation) +
    ε * (∑ j, a i j)^(1/p) * (E.derivative i).totalVariation.real univ)
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.add ((continuous_id'.mul continuous_const).mul continuous_const)
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hbound : C * volume.real E.carrier ≤ F 0 :=
    ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε)
  simpa only [F, zero_mul, add_zero, perimeter_toReal_of_finiteMoment ha hp hE] using hbound

/-- Infinite cost makes a finite lower bound automatic. Only in the finite
branch is it valid to pass to a real perimeter and extract first moments. -/
theorem cost_lower_of_finiteMoment (ha : Positive a) (hp : 1 ≤ p)
    (E : Region n)
    (H : E.FiniteMoment → C * volume.real E.carrier ≤ (perimeter a p E).toReal) :
    ENNReal.ofReal C ≤ cost a p E := by
  rcases lt_or_eq_of_le (le_top : cost a p E ≤ ∞) with h | h
  · rw [ENNReal.ofReal_le_iff_le_toReal h.ne, cost, ENNReal.toReal_div,
      le_div_iff₀ (ENNReal.toReal_pos E.positive.ne' E.finite.ne)]
    exact H ((cost_lt_top_iff_finiteMoment ha hp E).mp h)
  · rw [h]
    exact le_top

/-- Smooth any competitor by a compactly supported positive kernel of
arbitrarily small radius. The smoothed function itself need not have
compact support, and the exact integral is always the original volume. -/
theorem from_integrable_smooth (ha : Positive a) (hp : 1 ≤ p)
    (H : ∀ u : Point n → ℝ, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
      Integrable u volume →
      (∀ i, Integrable (fun x => weight a p i x * |fderiv ℝ u x (Pi.single i 1)|) volume) →
      C * (∫ x, u x) ≤ ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)|)
    (E : Region n) : ENNReal.ofReal C ≤ cost a p E := by
  apply cost_lower_of_finiteMoment ha hp
  intro hE
  refine radius_limit ha.nonneg hp E hE ?_
  intro ε hε
  obtain ⟨κ, hd, hc, hk, hn, hs⟩ := exists_smoothing_kernel n hε
  have hcontrol := smoothRegion_weight_control E hd hc hk hn hs hE ha.nonneg hp
  have htest := H (smoothRegion E κ) (smoothRegion_contDiff E hd hc)
    (smoothRegion_nonneg E hk) (smoothRegion_integrable E hd hc) (fun i => (hcontrol i).1)
  rw [smoothRegion_integral E hd hc hn] at htest
  exact htest.trans (Finset.sum_le_sum fun i _ => (hcontrol i).2)

/-- Compactly supported smooth tests suffice, without any support or
regularity assumption on the competing region. -/
theorem from_smooth (ha : Positive a) (hp : 1 ≤ p)
    (H : ∀ u : Point n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
      C * (∫ x, u x) ≤ ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)|)
    (E : Region n) : ENNReal.ofReal C ≤ cost a p E :=
  from_integrable_smooth ha hp (extend_smooth_test ha.nonneg hp H) E

/-- A smooth inequality priced at an explicit box proves its global
optimality, not just optimality among box-shaped competitors. -/
theorem box_optimal_of_smooth (ha : Positive a) (hp : 1 ≤ p)
    {l r : Point n} (hlr : ∀ i, l i < r i)
    (H : ∀ u : Point n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
      (∑ i, rowCharge a p l r i) * (∫ x, u x) ≤
        ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)|)
    (E : Region n) : cost a p (boxRegion l r hlr) ≤ cost a p E := by
  rw [box_cost ha.nonneg hp hlr]
  exact from_smooth ha hp H E

theorem boxWins_of_smooth (hp : 1 ≤ p)
    (H : ∀ a : Table n, Positive a → ∃ l r : Point n, (∀ i, l i < r i) ∧
      ∀ u : Point n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
        (∑ i, rowCharge a p l r i) * (∫ x, u x) ≤
          ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)|) :
    BoxWins n p := by
  intro a ha
  obtain ⟨l, r, hlr, h⟩ := H a ha
  exact ⟨boxRegion l r hlr, boxRegion_isBox hlr, box_optimal_of_smooth ha hp hlr h⟩

end Teichmuller

