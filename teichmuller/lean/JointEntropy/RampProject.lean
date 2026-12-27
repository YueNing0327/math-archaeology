import JointEntropy.RampDefs
import JointEntropy.RampArea
import JointEntropy.RampMass
import JointEntropy.RampWidth

/-! At the endpoint the product of the omitted-axis widths and the
averaging factor restores one complete cell volume. The two physical
price terms therefore use exactly the same grid normalization. -/
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ}

theorem axes_one [NeZero m] (k : Fin d) (P : Cell d m → ℝ) :
    (m:ℝ)^d * axes k 1 P = ∑ x, P x := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [axes, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : 1/(m:ℝ) * omitMass x k 1 = mass x 1 := by
    rw [omitMass, mass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), width_one]
  rw [← mul_assoc (1/(m:ℝ)), he]
  simp only [mass, width_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hm), one_mul]

theorem projection_one [NeZero m] (D : Set (Cell d m)) (k : Fin d) :
    (m:ℝ)^d * projection D k 1 = projMass D k := by
  simp only [projection, axes_one, len_one, projMass]

theorem prices_one [NeZero m] (r : ℝ) {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (k : Fin d) :
    (m:ℝ)^d * prices r f k 1 = lateral r (active f 0) (subgraph f) k := by
  rw [prices, axes_one, lateral]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact plane_area (f := strand f k x) r (fun i => hf _) (fun i => hf1 _)

/-- The retained rebate is attached to the difference between projection
and price, not to the projection alone. -/
theorem demand_eq (p r : ℝ) (c : Pt d) (f : Cell d m → ℝ) (t : ℝ) :
    demand p r c f t = ∑ k, (qMean p c k * projection (active f 0) k t -
      qHat p c k * (projection (active f 0) k t - prices r f k t)) := by
  unfold demand
  refine Finset.sum_congr rfl fun k _ => ?_
  have he (x : Cell d m) : deck (strand f k x) = line (active f 0) k x := rfl
  simp only [projection, prices, axes, net, he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

end JointEntropy.Grid.Ramp
