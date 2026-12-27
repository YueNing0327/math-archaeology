import JointEntropy.ThreeDefs

/-! Exact regrouping of signed coordinate increments into one-dimensional
rises. Both endpoint evaluations retain the same transverse cell average;
no sign, monotonicity or connectedness hypothesis is involved. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Three
variable {m : ℕ}

private theorem delta_point (i : Fin 2) (j : Fin m) (x : Cell 1 m) (y : Pt 1) (t s : ℝ) :
    update (point (i.insertNth j x) (i.insertNth t y)) i s =
      i.insertNth s (point x y) := by
  rw [Fin.eq_insertNth_iff, update_self, Fin.removeNth_update]
  refine ⟨rfl, ?_⟩
  funext k
  simp [Fin.removeNth, point]

theorem delta_insert {w : Pt 2 → ℝ} (hw : Continuous w)
    (i : Fin 2) (j : Fin m) (x : Cell 1 m) :
    delta w i (i.insertNth j x) = avg x (fun y =>
      w (i.insertNth (edgeTop j) y) - w (i.insertNth (edgeBot j) y)) := by
  let z : Cell 2 m := i.insertNth j x
  let g (u : Pt 2) := w (update u i (edgeTop (z i))) - w (update u i (edgeBot (z i)))
  have hg : Continuous g :=
    (hw.comp (continuous_id'.update i continuous_const)).sub
      (hw.comp (continuous_id'.update i continuous_const))
  have hpoint : Continuous (point z) := by unfold point; fun_prop
  calc
    _ = ∫ y in unit 1, ∫ t in Ioo (0:ℝ) 1, g (point z (i.insertNth t y)) :=
      unit_split (hg.comp hpoint) i
    _ = _ := by
      simp only [avg, g, z, delta_point, Fin.insertNth_apply_same, setIntegral_const,
        Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, one_smul]

theorem delta_rise [NeZero m] {w : Pt 2 → ℝ} (hw : Continuous w)
    (A : Board m) (i : Fin 2) :
    weightSum (delta w i) A =
      ∑ x : Cell 1 m, avg x (fun y => rise (slices A i x) (fun t => w (i.insertNth t y))) := by
  let e : Cell 1 m × Fin m ≃ Cell 2 m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [weightSum, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpt : Continuous (point x) := by unfold point; fun_prop
  have hi (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable (fun y => (slices A i x).indicator (fun a =>
        w (i.insertNth (edgeTop a) (point x y)) - w (i.insertNth (edgeBot a) (point x y))) j)
        (volume.restrict (unit 1)) := by
    by_cases h : j ∈ slices A i x
    · simp only [indicator_of_mem h]
      exact unit_integrable ((hw.comp (continuous_const.finInsertNth i hpt)).sub
        (hw.comp (continuous_const.finInsertNth i hpt)))
    · simp only [indicator_of_notMem h]
      exact integrable_zero _ _ _
  unfold avg rise
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A.indicator (delta w i) (i.insertNth j x) = _
  by_cases h : j ∈ slices A i x
  · rw [indicator_of_mem (show i.insertNth j x ∈ A from h), delta_insert hw]
    simp only [indicator_of_mem h, avg]
  · rw [indicator_of_notMem (show i.insertNth j x ∉ A from h)]
    simp [h]

end JointEntropy.Grid.Three
