import JointEntropy.CompFiniteSort
import JointEntropy.TenCompLimit
import JointEntropy.TenCompBound
import JointEntropy.TenCompArea
import JointEntropy.CompApprox

/-! Approximation of the compensated column bill for a fixed measurable label
w. Both diagrams use the same labels. The density bound is uniform only on
the occupied window, so the dominator is cut off outside that window. -/
noncomputable section
namespace JointEntropy.Ten.Comp
open Set MeasureTheory Filter
open scoped Topology

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ} {w : ℝ → ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem total_column_integrable (hr : admissible r) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : IntegrableOn w U) :
    Integrable (fun x => total r w (transverse U I x)) volume := by
  obtain ⟨hl, _, _, _, hlR, _⟩ := mid_row_geometry (δ := volume.restrict U) hR hs hI
  refine (total_area hr hU hS hUs hR hs hI hw
    (hi.integrable.bdd_mul (c := R) hl.aestronglyMeasurable ?_)).1
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hlR y).1]
  exact (hlR y).2

omit [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)] in
private theorem transverse_meas (hU : MeasurableSet U)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (x : ℝ) :
    MeasurableSet (transverse U I x) :=
  hU.inter (show MeasurableSet {y | x ∈ I y} from measurable_prodMk_right hI)

/-- Pointwise convergence of the column sections suffices, even at sections
of limiting mass zero. No uniform bound on the logarithmic tag is assumed. -/
theorem total_integral_limit {J : ℕ → ℝ → Set ℝ}
    (hr : admissible r) (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : IntegrableOn w U)
    (hJ : ∀ n, MeasurableSet {z : ℝ × ℝ | z.2 ∈ J n z.1})
    (hb : ∀ n y, J n y ⊆ Ioo 0 R)
    (hc : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ transverse U (J n) x ↔
      y ∈ transverse U I x) :
    Tendsto (fun n => ∫ x, total r w (transverse U (J n) x)) atTop
      (𝓝 (∫ x, total r w (transverse U I x))) := by
  have hu : volume U = 1 := by rw [← Measure.restrict_apply_univ, measure_univ]
  have hf : volume U ≠ ⊤ := by simp [hu]
  obtain ⟨C, _, hC⟩ := total_bound hr hU hu hi
  refine tendsto_integral_of_dominated_convergence
    ((Ioo (0:ℝ) R).indicator (fun _ => C))
    (fun n => (total_column_integrable hr hU hS hUs hR (hb n) (hJ n) hw hi).aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne))
    ?_ ?_
  · intro n
    filter_upwards with x
    by_cases h : x ∈ Ioo 0 R
    · rw [indicator_of_mem h, Real.norm_eq_abs]
      exact hC _ (transverse_meas hU (hJ n) x) (fun _ hy => hy.1)
    · have he : transverse U (J n) x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => h (hb n y hy.2)
      rw [indicator_of_notMem h, he, total_empty, norm_zero]
  · filter_upwards [hc] with x hx
    exact total_limit hr hU hf hi (fun n => transverse_meas hU (hJ n) x)
      (fun _ _ hy => hy.1) (transverse_meas hU hI x) (fun _ hy => hy.1) hx

/-- Pass one finite-row comparison to a general measurable diagram.
Approximate and compressed indicators converge on the same subsequence. -/
theorem continuum_sort (hr : admissible r) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hw : Measurable w)
    (hi : IntegrableOn w U)
    (hsuper : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U →
      total r w A + total r w B ≤ total r w (A ∪ B) + total r w (A ∩ B)) :
    (∫ x, total r w (transverse U I x)) ≤
      ∫ x, total r w (transverse U (bottomRows I) x) := by
  obtain ⟨J, hJ, hb, hf, hc, hc'⟩ := JointEntropy.Comp.approx_rows hU hR hs hI
  have hleft := total_integral_limit hr hU hS hUs hR hI hw hi hJ hb hc
  have hright := total_integral_limit (J := fun n => bottomRows (J n))
    hr hU hS hUs hR (bottom_graph hI) hw hi (fun n => bottom_graph (hJ n))
    (fun n => bottom_bounded hR (hb n)) hc'
  exact le_of_tendsto_of_tendsto hleft hright
    (.of_forall fun n => JointEntropy.Comp.finite_sort hU (hJ n) (hb n) (hf n) (total_empty r w) hsuper)

end JointEntropy.Ten.Comp
