import JointEntropy.RampDefs
import JointEntropy.RampMass
import JointEntropy.RampContinuity
import JointEntropy.RampWidth

/-!
# Base dimension and initial data for the growing-cube induction

The zero-dimensional product has volume one, not zero. In positive
dimension, clipping at zero instead gives the empty product *set*.
Weighted band continuity is used without assuming the logarithmic price
alone is continuous at a vanishing width.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {p r : ℝ}

theorem base_claim (hp : 1 < p) (r : ℝ) : Claim 0 m p r := by
  intro c _ f hf t ht
  have hp0 := zero_lt_one.trans hp
  have hg : gMean p c = 1 := by
    simp [gMean, disc, powerSum, measureReal_def, unit_volume]
  have hd : demand p r c f t = 0 := by simp [demand]
  rw [hg, hd, one_mul, add_zero]
  apply le_of_eq
  unfold bulk pay weightSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have hb : productBox x t = unit 0 := by
    ext u
    simp [productBox, unit]
  have hr : ∀ y : Pt 0, rootCost p c (min (f x) t) y = min (f x) t := by
    intro y
    rw [rootCost, show powerSum p c y = 0 by simp [powerSum], add_zero, one_div,
      Real.rpow_rpow_inv (le_min (hf x) ht.1) hp0.ne']
  have hm : mass x t = 1 := by simp [mass]
  rw [hm, one_mul]
  by_cases hx : x ∈ active f 0
  · rw [indicator_of_mem hx, hb]
    simp_rw [hr]
    simp [measureReal_def, unit_volume]
  rw [indicator_of_notMem hx]
  have he : f x = 0 := (not_lt.mp (show ¬ 0 < f x from hx)).antisymm (hf x)
  rw [he, min_eq_left ht.1]

theorem demand_continuous (p : ℝ) (hr : 9 ≤ r) (c : Pt d)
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

theorem bulk_zero {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) : bulk f 0 = 0 := by
  simp [bulk, fun x => min_eq_right (hf x)]

theorem pay_zero (p : ℝ) (c : Pt (d+1)) (D : Set (Cell (d+1) m))
    (f : Cell (d+1) m → ℝ) : pay p c D f 0 = 0 := by
  have he (x : Cell (d+1) m) : productBox x 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have h := hy 0 (mem_univ _)
    simp [span] at h
  simp [pay, weightSum, he, indicator_apply]

end JointEntropy.Grid.Ramp
end
