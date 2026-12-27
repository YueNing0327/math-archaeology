import JointEntropy.RampMass
import JointEntropy.RampScale
import JointEntropy.GridUpperCharge

/-! Weighted slice counting for clipped cells. The proof does not cancel
the width of any individual cell, so it also works when the cut misses it. -/

open Function Set
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ}

private theorem mass_updated (x : Cell d m) (k : Fin d) (i : Fin m) (t : ℝ) :
    mass (update x k i) t = omitMass x k t * width i t := by
  rw [mass, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self]
  refine congrArg (· * width i t) (Finset.prod_congr rfl ?_)
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem axes_weighted [NeZero m] (D : Set (Cell d m)) (k : Fin d) (t : ℝ)
    (F : Set (Fin m) → ℝ) :
    axes k t (fun x => len (line D k x) t * F (line D k x)) =
      weightSum (fun x => mass x t * F (line D k x)) D := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ hm
  rw [axes, weightSum, ← mul_assoc, mul_one_div_cancel hm, one_mul, ← sum_update k]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [len_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ line D k x
  · rw [indicator_of_mem hi, indicator_of_mem (show update x k i ∈ D from hi),
      mass_updated, line_update, mul_assoc]
  · rw [indicator_of_notMem hi,
      indicator_of_notMem (show update x k i ∉ D from hi), zero_mul, mul_zero]

end JointEntropy.Grid.Ramp
