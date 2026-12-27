import JointEntropy.NarrowRampDefs
import JointEntropy.LowPrice
import JointEntropy.NarrowRampArea

/-! Endpoint of the projection rebate at the 1/6-displacement tariff.
The measure conversion uses the original grid identity axes_one. -/
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp (axes axes_one active strand deck projection)

variable {d m : ℕ}

theorem prices_one [NeZero m] (P : Low.Tariff) {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (k : Fin d) :
    (m:ℝ)^d * prices P f k 1 = lateral P (active f 0) (subgraph f) k := by
  rw [prices, axes_one, lateral]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact plane_area (f := strand f k x) P (fun i => hf _) (fun i => hf1 _)

/-- The retained rebate is attached to the difference between projection
and price, not to the projection alone. -/
theorem demand_eq (p : ℝ) (P : Low.Tariff) (c : Pt d) (f : Cell d m → ℝ) (t : ℝ) :
    demand p P c f t = ∑ k, (qMean p c k * projection (active f 0) k t -
      qHat p c k * (projection (active f 0) k t - prices P f k t)) := by
  unfold demand
  refine Finset.sum_congr rfl fun k _ => ?_
  have he (x : Cell d m) : deck (strand f k x) = line (active f 0) k x := rfl
  simp only [projection, prices, axes, net, he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

end JointEntropy.Grid.Narrow.Ramp
