import JointEntropy.DecRampContinuity

/-! Initial value and continuity of the ten-dimensional clipped invoice.
In dimension zero its transverse sum is empty, independently of the price. -/

open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  weighted_price_abs weighted_price_continuous weighted_band_continuous plane_continuous
  prices_cap plane_cap demand_continuous demand_zero base_claim

variable {d m : ℕ} {p r : ℝ}

theorem base_claim (hp : 1 < p) (r : ℝ) : Claim 0 m p r := by
  intro c hc f hf t ht
  simpa only [demand, JointEntropy.Grid.Ramp.demand, Finset.univ_eq_empty,
    Finset.sum_empty] using
    JointEntropy.Grid.Ramp.base_claim hp r c hc f hf t ht

theorem demand_continuous (p : ℝ) (hr : Ten.admissible r) (c : Pt d)
    {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ContinuousOn (demand p r c f) (Icc 0 1) := by
  unfold demand axes
  refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
  refine continuousOn_finsetSum _ fun x _ => ?_
  have hm : Continuous (omitMass x k) :=
    continuous_finsetProd _ fun j _ => width_continuous (x j)
  have hs (i : Fin m) : 0 ≤ strand f k x i := hf _
  have hl := (len_continuous (deck (strand f k x))).pow 2
  exact hm.continuousOn.mul ((continuousOn_const.mul hl.continuousOn).add
    (continuousOn_const.mul (plane_continuous hr hs)))

theorem demand_zero (p r : ℝ) (c : Pt d)
    {f : Cell d m → ℝ} (_hf : ∀ x, 0 ≤ f x) : demand p r c f 0 = 0 := by
  have hw (i : Fin m) : width i 0 = 0 := by simp [width, span]
  have hl (A : Set (Fin m)) : len A 0 = 0 := by simp [len, cut]
  simp [demand, axes, net, hl, plane, band, indicator_apply, hw]


end JointEntropy.Grid.Dec.Ramp
