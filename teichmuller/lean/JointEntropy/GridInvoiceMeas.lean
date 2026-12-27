import JointEntropy.GridInvoiceDefs

/-! The sectional price is measurable in all coordinates, including
the redundant coordinate that is replaced when taking a section. -/
namespace JointEntropy.Grid
open MeasureTheory Set Function
variable {d : ℕ} {r : ℝ} {S : Set (Pt d)}

theorem invoice_fiber_graph (hS : MeasurableSet S) (k : Fin d) :
    MeasurableSet {z : Pt d × ℝ | z.2 ∈ fiber S k z.1} :=
  (continuous_update k).measurable hS

theorem invoice_fiber_measurable (hS : MeasurableSet S) (k : Fin d) (x : Pt d) :
    MeasurableSet (fiber S k x) :=
  measurable_prodMk_left (invoice_fiber_graph hS k)

theorem invoice_fiber_sub (hsub : S ⊆ unit d) (k : Fin d) (x : Pt d) :
    fiber S k x ⊆ Ioo 0 1 := by
  intro t ht
  simpa only [update_self] using hsub ht k (mem_univ _)

theorem invoice_length_measurable (hS : MeasurableSet S) (k : Fin d) :
    Measurable (fun x => volume.real (fiber S k x)) :=
  (measurable_measure_prodMk_left (ν := volume) (invoice_fiber_graph hS k)).ennreal_toReal

theorem unitCost_measurable (hr : 9 ≤ r) (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => unitCost (midB r) (fiber S k x)) := by
  have hg := invoice_fiber_graph hS k
  have hw := invoice_length_measurable hS k
  have he := row_height zero_le_one (invoice_fiber_sub hsub k) hg (by norm_num : (0:ℝ) ≤ 0.173)
  have hm : Measurable (fun x => height 0.173 (fiber S k x)) := by
    simp_rw [he]
    exact initialHeight_measurable (rate_bounds (d := 0.173) (by norm_num)).1
      (rows_measurable hg) (fun _ => rowIndicator_mem _)
  have hv : Measurable (fun x => midVerticalCost (fiber S k x)) := by
    simp_rw [mid_verticalCost_eq]
    exact ((measurable_const.mul hm).div hw).sub hw.log
  exact hv.add ((midB_continuous hr).measurable.comp hv)

theorem price_measurable (hr : 9 ≤ r) (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => sectionPrice (midB r) (fiber S k x)) :=
  (invoice_length_measurable hS k).mul (unitCost_measurable hr hS hsub k)

end JointEntropy.Grid
