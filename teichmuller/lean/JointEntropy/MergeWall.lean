import JointEntropy.MergeDefs

/-! Reindex the whole grid by the cell on the base and the cell in the
chosen direction. Only the orthogonal coordinates are averaged when
charging the upper face. The final jump sees the exterior value zero. -/

noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

private theorem wall_reindex (i : Fin (d+1)) (g : Cell (d+1) m → ℝ) :
    (∑ z, g z) = ∑ x : Cell d m, ∑ j : Fin m, g (i.insertNth j x) := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  rfl

private theorem wall_jump (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (x : Cell d m) (j : Fin m) :
    let u := A.indicator (fun _ => (1:ℝ))
    |u (i.insertNth j x) - after (i.insertNth j x) i u| = jump (slices A i x) j := by
  simp [after, jump, slices, indicator_apply]

private theorem wall_point (i : Fin (d+1)) (j : Fin m) (x : Cell d m) (y : Pt d) (s : ℝ) :
    update (point (i.insertNth j x) (i.insertNth s y)) i (topPoint (i.insertNth j x) i) =
      i.insertNth (edgeTop j) (point x y) := by
  rw [Fin.eq_insertNth_iff, update_self, Fin.removeNth_update]
  constructor
  · simp [topPoint, edgeTop]
  · funext k
    simp [Fin.removeNth, point]

/-- The physical integral of a single face, with the base normalization. -/
theorem topWall_avg [NeZero m] {w : Pt (d+1) → ℝ} (hw : Continuous w)
    (i : Fin (d+1)) (j : Fin m) (x : Cell d m) :
    (m:ℝ)^d * topWall w i (i.insertNth j x) =
      avg x (fun y => w (i.insertNth (edgeTop j) y)) := by
  let z : Cell (d+1) m := i.insertNth j x
  let f : Pt (d+1) → ℝ := fun u => w (update u i (topPoint z i))
  have hf : Continuous f := hw.comp (continuous_id'.update i continuous_const)
  have hpt : Continuous (point z) := by unfold point; fun_prop
  calc
    _ = avg z f := by rw [topWall, ← mul_assoc, ← pow_succ, avg_eq_box]
    _ = ∫ y in unit d, ∫ t in Ioo (0:ℝ) 1, f (point z (i.insertNth t y)) :=
      unit_split (hf.comp hpt) i
    _ = _ := by
      simp only [avg, f, z, wall_point, setIntegral_const, Real.volume_real_Ioo, sub_zero,
        max_eq_left zero_le_one, one_smul]

/-- Summation over all walls, regrouped by the actual line. -/
theorem gridCost_fence [NeZero m] (w : Pt (d+1) → ℝ) (hw : Continuous w)
    (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    (m:ℝ)^d * gridCost w i A =
      ∑ x, avg x (fun y => fence (slices A i x) (fun t => w (i.insertNth t y))) := by
  rw [gridCost, gridVar, wall_reindex i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hi (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable (fun y => w (i.insertNth (edgeTop j) (point x y)) * jump (slices A i x) j)
        (volume.restrict (unit d)) := by
    have hpt : Continuous (point x) := by unfold point; fun_prop
    exact unit_integrable ((hw.comp (continuous_const.finInsertNth i hpt)).mul continuous_const)
  unfold avg fence
  rw [Finset.mul_sum, integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, topWall_avg hw, integral_mul_const]
  exact congrArg _ (wall_jump A i x j)

end JointEntropy.Grid
end
