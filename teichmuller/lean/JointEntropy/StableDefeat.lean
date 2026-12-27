import JointEntropy.StableDefs

/-!
# Defeat and the balanced row gap

The scaled table describes the reference box only; the competing region
and its charges are always in the original coordinates. The finite-moment
condition is deduced from strict defeat before converting any cost to ℝ.
-/

open MeasureTheory
open scoped ENNReal
namespace Teichmuller.Mix

variable {n : ℕ} {p : ℝ} {a : Table n} {s : Point n} {E : Region n}

theorem flowPay_sum (hp : 1 < p) (ha : Positive a) (hs : ∀ i, 0 < s i)
    (hE : E.FiniteMoment) :
    (∑ i, flowPay a p s E i) = boxObjective a p s - (cost a p E).toReal := by
  unfold flowPay
  rw [Finset.sum_sub_distrib, ← unit_boxObjective, boxObjective_scaled ha hp.le hs,
    mul_one, ← Finset.sum_div, cost, ENNReal.toReal_div,
    perimeter_toReal_of_finiteMoment ha.nonneg hp.le hE, measureReal_def]

private theorem gap_iff (hp : 1 < p) (ha : Positive a) (hs : ∀ i, 0 < s i)
    (hE : E.FiniteMoment) :
    0 < ∑ i, flowPay a p s E i ↔ cost a p E < ENNReal.ofReal (boxObjective a p s) := by
  rw [flowPay_sum hp ha hs hE, sub_pos, lt_iff_not_ge (a := cost a p E),
    ENNReal.ofReal_le_iff_le_toReal (hE.cost_lt_top ha.nonneg hp.le).ne, not_le]

/-- Extract strict row gain at a balanced scale, with a genuine finite
first moment of every directional variation. -/
theorem defeat_data [NeZero n] (hp : 1 < p) (h : Defeat n p) :
    ∃ (a : Table n) (s : Point n) (E : Region n), Positive a ∧ (∀ i, 0 < s i) ∧
      E.FiniteMoment ∧ InBalance (scaledTable a p s) p ∧ 0 < ∑ i, flowPay a p s E i := by
  obtain ⟨a, ha, E, he⟩ := h
  obtain ⟨s, hs, _, hbal⟩ := exists_balanced_scale ha hp.le
  have hwidth (i : Fin n) : (-s) i < s i := neg_lt_self (hs i)
  have hgap := he _ (boxRegion_isBox hwidth)
  rw [centered_box_cost ha.nonneg hp.le hs hwidth] at hgap
  have hfin := (cost_lt_top_iff_finiteMoment ha hp.le E).mp
    (hgap.trans_le le_top)
  exact ⟨a,s,E,ha,hs,hfin,hbal,(gap_iff hp ha hs hfin).mpr hgap⟩

/-- Balance makes this particular reference box globally minimal among
boxes, so a strict gain against it defeats every translated box as well. -/
theorem defeat_of_data [NeZero n] (hp : 1 < p) (ha : Positive a) (hs : ∀ i, 0 < s i)
    (hE : E.FiniteMoment) (hb : InBalance (scaledTable a p s) p)
    (hg : 0 < ∑ i, flowPay a p s E i) : Defeat n p := by
  obtain ⟨t, ht, _, B, _, _, hcost, hbest⟩ := best_box_centered ha hp.le
  have hmin := (box_min_iff_balance ha hp.le hs).mpr hb t ht
  have hgap := (gap_iff hp ha hs hE).mp hg
  refine ⟨a, ha, E, fun D hD => hgap.trans_le ?_⟩
  exact (ENNReal.ofReal_le_ofReal hmin).trans (hcost.ge.trans (hbest D hD))

end Teichmuller.Mix
