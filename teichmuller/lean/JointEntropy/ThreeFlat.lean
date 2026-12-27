import JointEntropy.ThreeFlatDefs
import JointEntropy.ThreeDelta
import JointEntropy.ThreeRise

/-! On a framed window each transverse cell sees either a whole side of
the window or the empty set. Replace the side by its initial interval in
the convex rise estimate before averaging the transverse variable. -/

open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Three

variable {m : ℕ} {w : Pt 2 → ℝ}

private theorem window_slice (D : Window m) (i : Fin 2) (x : Cell 1 m) :
    slices (frame D) i x = if x ∈ base D i then D i else ∅ := by
  ext j
  rw [slices, mem_ofPred_eq, frame, mem_univ_pi, Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Fin.forall_fin_one, base, opposite, mem_ofPred_eq]
  by_cases hx : x 0 ∈ D (i.succAbove 0) <;> simp [hx]

private theorem cell_flat [NeZero m] (hw : Continuous w) (i : Fin 2)
    (hc : ∀ y : Pt 1, ConvexOn ℝ univ (fun t => w (i.insertNth t y)))
    {X : Set (Fin m)} (hX : spanOK X) (x : Cell 1 m) :
    avg x (fun y => w (i.insertNth (frac X) y)) - avg x (fun y => w (i.insertNth 0 y)) ≤
      avg x (fun y => rise X (fun t => w (i.insertNth t y))) := by
  have hpt : Continuous (point x) := by unfold point; fun_prop
  have hwt (t : ℝ) : Continuous (fun u => w (i.insertNth t (point x u))) :=
    hw.comp (continuous_const.finInsertNth i hpt)
  have hr : Continuous (fun u => rise X (fun t => w (i.insertNth t (point x u)))) := by
    unfold rise
    refine continuous_finsetSum _ fun j _ => ?_
    by_cases hj : j ∈ X
    · simp only [indicator_of_mem hj]
      exact (hwt _).sub (hwt _)
    · simp only [indicator_of_notMem hj]
      exact continuous_const
  have hi (t : ℝ) := (unit_integrable (hwt t)).integrable
  unfold avg
  rw [← integral_sub (hi (frac X)) (hi 0)]
  exact integral_mono ((hi _).sub (hi _)) (unit_integrable hr)
    fun u => rise_convex hX (hc (point x u))

theorem rectPay_flat [NeZero m] (hw : Continuous w) (i : Fin 2)
    (hc : ∀ y : Pt 1, ConvexOn ℝ univ (fun t => w (i.insertNth t y)))
    {D : Window m} (hD : valid D) :
    flat w i D (frac (D i)) + (count (D i)-1) * flat w i D 0 ≤ rectPay w i D := by
  have h : flat w i D (frac (D i)) - flat w i D 0 ≤ weightSum (delta w i) (frame D) := by
    rw [delta_rise hw, flat, flat, weightSum, weightSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ base D i
    · rw [indicator_of_mem hx, indicator_of_mem hx, window_slice, ite_eq_left hx]
      exact cell_flat hw i hc (hD i) x
    · simp [hx, window_slice, avg, rise]
  change _ ≤ weightSum (delta w i) (frame D) + count (D i) * flat w i D 0
  linarith only [h]

end JointEntropy.Grid.Three

