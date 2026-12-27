import JointEntropy.CutDefs
import JointEntropy.CutPull

/-! The two physical end walls correspond to the two lifts of the same
positive endpoint. Flipping a single sign pairs the lifts, so their mean
counts each orthant endpoint once. No symmetry of the test function is used. -/

open MeasureTheory Function Teichmuller
namespace JointEntropy.Grid

variable {d : ℕ} {a : Table (d+1)} {p : ℝ} {u : Pt (d+1) → ℝ}

theorem wall_continuous (hp : 1 ≤ p) (hu : Continuous u) (i : Fin (d+1)) :
    Continuous (fun x => boundaryPair a p u i x 1 / 2) := by
  have h : Continuous (fun x => weight a p i x * u x) := (weight_continuous a hp i).mul hu
  exact ((h.comp (continuous_id'.update i continuous_const)).add
    (h.comp (continuous_id'.update i continuous_const))).div_const 2

private def flipSign (i : Fin d) : Equiv.Perm (Sign d) where
  toFun e := update e i (!(e i))
  invFun e := update e i (!(e i))
  left_inv e := by simp
  right_inv e := by simp

private theorem endpoint_lift (k : Fin (d+1)) (i : Fin d) (e f : Sign d) (y : Pt d)
    (hoff : ∀ j, j ≠ i → f j = e j) :
    liftPt k f (update y i 1) = update (liftPt k e y) (k.succAbove i)
      (if f i then 1 else -1) := by
  unfold liftPt
  rw [← Fin.insertNth_update]
  congr 1
  funext j
  by_cases hj : j = i
  · simp [reflectPt, hj]
  · simp [reflectPt, update_of_ne hj, hoff j hj]

private theorem endpoint_pair (k : Fin (d+1)) (i : Fin d) (e : Sign d) (y : Pt d)
    (g : Pt (d+1) → ℝ) :
    g (update (liftPt k e y) (k.succAbove i) (-1)) +
      g (update (liftPt k e y) (k.succAbove i) 1) =
    g (liftPt k e (update y i 1)) + g (liftPt k (flipSign i e) (update y i 1)) := by
  have hoff : ∀ j, j ≠ i → flipSign i e j = e j :=
    fun _ hj => update_of_ne hj _ _
  have hflip : flipSign i e i = !(e i) := update_self _ _ _
  rw [endpoint_lift k i e e y (fun _ _ => rfl), endpoint_lift k i e _ y hoff, hflip]
  cases e i <;> simp [add_comm]

theorem wall_sum (hp : 1 ≤ p) (hu : Continuous u) (k : Fin (d+1)) (i : Fin d) :
    (∑ e : Sign d, ∫ y in unit d, boundaryPair a p u (k.succAbove i) (liftPt k e y) 1 / 2) =
      ∑ e : Sign d, ∫ y in unit d,
        tangentFee a p k i (update y i 1) * u (liftPt k e (update y i 1)) := by
  let g (e : Sign d) (y : Pt d) :=
    tangentFee a p k i (update y i 1) * u (liftPt k e (update y i 1))
  have hg (e : Sign d) : IntegrableOn (g e) (unit d) :=
    unit_integrable (((tangentFee_continuous a hp k i).mul
      (hu.comp (liftPt_continuous k e))).comp (continuous_id'.update i continuous_const))
  have he (e : Sign d) (y : Pt d) :
      boundaryPair a p u (k.succAbove i) (liftPt k e y) 1 =
        g e y + g (flipSign i e) y := by
    simpa only [boundaryPair, g, tangent_lift] using
      endpoint_pair k i e y (fun x => weight a p (k.succAbove i) x * u x)
  let G (e : Sign d) := ∫ y in unit d, g e y
  calc
    _ = ∑ e : Sign d, (G e + G (flipSign i e)) / 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [he, integral_div, integral_add (hg e) (hg (flipSign i e)), G]
    _ = ∑ e : Sign d, G e := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp (flipSign i) G]
      ring

end JointEntropy.Grid

