import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisSector

/-! Integrate the occupied cells of a real slice before summing.
The two coordinates updated by the slice account for exactly m²
copies of a cell. The untouched coordinate fixes the outer segment. -/
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Ramp
variable {m n : ℕ}

private theorem cell_int (I : Quart.Rows m) (R : Fin m → Fin m → ℝ) (l j k : Fin m) :
    IntegrableOn (fun x => if j ∈ I k then
      R j k * ∫ y in segment j, width k (min x y) else 0) (segment l) := by
  by_cases h : j ∈ I k
  · simp only [ite_eq_left h]
    let f := fun z : ℝ × ℝ => width k (min z.1 z.2)
    have hc : Continuous f := (width_continuous k).comp (continuous_fst.min continuous_snd)
    have hi : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hs (a : Fin m) : segment a ⊆ Icc (0:ℝ) 1 := (segment_sub a).trans Ioo_subset_Icc_self
    have hprod : Integrable f ((volume.restrict (segment l)).prod (volume.restrict (segment j))) := by
      rw [Measure.prod_restrict]
      exact hi.mono_set (prod_mono (hs l) (hs j))
    exact hprod.integral_prod_left.const_mul _
  · simp only [ite_eq_right h]
    exact integrableOn_zero

theorem used_int (I : Quart.Rows m) (R : Fin m → Fin m → ℝ) (l : Fin m) :
    IntegrableOn (fun x => used x I R) (segment l) :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => cell_int I R l j k

theorem used_integral (I : Quart.Rows m) (R : Fin m → Fin m → ℝ) (l : Fin m) :
    (∫ x in segment l, used x I R) =
      ∑ j, ∑ k, if j ∈ I k then R j k * sector l j k else 0 := by
  unfold used
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => cell_int I R l j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => cell_int I R l j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j ∈ I k
  · simp only [ite_eq_left h, integral_const_mul, sector]
  · simp only [ite_eq_right h, integral_zero]

theorem spent {m n : ℕ} [NeZero m] (A : Set (Cell n m)) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (∑ a : Cell n m, ∫ x in segment (a i), used x (plane A a j k) (baseR A a i j k)) =
      (m:ℝ)^2 * weightSum (fun a => excess A i j k a * sector (a i) (a j) (a k)) A := by
  let W := A.indicator (fun a => excess A i j k a * sector (a i) (a j) (a k))
  calc
    _ = ∑ a, ∑ y, ∑ z, W (point a j k y z) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [used_integral]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      have he : y ∈ plane A a j k z ↔ point a j k y z ∈ A := by
        change update (update a k z) j y ∈ A ↔ update (update a j y) k z ∈ A
        rw [update_comm hjk]
      simp only [W, indicator_apply, he, baseR, point, update_of_ne hki.symm,
        update_of_ne hij, update_of_ne hjk, update_self]
    _ = (m:ℝ) * ∑ a, ∑ z, W (update a k z) :=
      sum_update j (fun a => ∑ z, W (update a k z))
    _ = _ := by rw [sum_update, sq, mul_assoc]; rfl

end JointEntropy.Grid.MinAxis
