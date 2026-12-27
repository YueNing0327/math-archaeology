import JointEntropy.TenIrregular
import JointEntropy.DecNormalLimit
import JointEntropy.DecNormalInvoice
import JointEntropy.GridNormalPatch
import JointEntropy.GridApprox

/-! The ten-dimensional normal test at any governed exponent. The
dimension d of the remaining face is arbitrary, including d = 0, so the
same statement is available for every merged row. -/

open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Dec

variable {d : ℕ} {r p : ℝ} {c : Pt d} {S : Set (Pt d)}

theorem invoice_eq (hr : Ten.admissible r) (hS : MeasurableSet S)
    (hs : S ⊆ unit d) (k : Fin d) :
    IntegrableOn (fun x => unitCost (Ten.B r) (fiber S k x)) S ∧
      invoice (Ten.B r) S k = ∫ x in S, unitCost (Ten.B r) (fiber S k x) :=
  invoice_of_bound hS hs k (unitCost_measurable hr hS hs k)
    (unitCost_dom hr) (sectionPrice_bound hr)

private theorem physical_limit {U : Set (Pt d)} {w : Pt d → ℝ}
    {A : ℕ → Set (Pt d)} {B : Set (Pt d)} (hU : MeasurableSet U) (hw : IntegrableOn w U)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U) (hb : MeasurableSet B)
    (hc : ∀ᵐ y : Pt d, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => ∫ y in A n, w y) atTop (𝓝 (∫ y in B, w y)) := by
  simp_rw [← integral_indicator (hm _), ← integral_indicator hb]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖U.indicator w y‖)
    (fun n => ((integrable_indicator_iff (hm n)).mpr (hw.mono_set (hs n))).aestronglyMeasurable)
    ((integrable_indicator_iff hU).mpr hw).norm ?_ ?_
  · intro n
    filter_upwards with y
    by_cases hy : y ∈ A n
    · rw [indicator_of_mem hy, indicator_of_mem (hs n hy)]
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · filter_upwards [hc] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hy] with n hn
    by_cases hy' : y ∈ B
    · rw [indicator_of_mem hy', indicator_of_mem (hn.mpr hy')]
    · rw [indicator_of_notMem hy', indicator_of_notMem (mt hn.mp hy')]

/-- The grid comparison uses only the original physical section and the
ten-dimensional irregular-line theorem; its premium is never rescaled. -/
theorem normal_integral (hg : Ten.governs r p) (hp : 1 < p) (hc : 0 ≤ c)
    (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * invoice (Ten.B r) S k := by
  obtain ⟨m,A,hm,hconv⟩ := grid_approx hS hs
  have hh (n : ℕ) := region_measurable (A n)
  have hsub (n : ℕ) := region_sub (A n)
  have hw : Continuous (fun x => gMean p c - disc p (powerSum p c x)) :=
    continuous_const.sub (disc_power_continuous hp hc)
  have hl := physical_limit (unit_measurable d) (unit_integrable hw) hh hsub hS hconv
  have hi := tendsto_finsetSum Finset.univ fun k _ =>
    (invoice_limit hg.1 hh hsub hS hs hconv k).const_mul (qHat p c k)
  refine le_of_tendsto_of_tendsto hl hi (.of_forall fun n => ?_)
  have : NeZero (m n) := ⟨hm n⟩
  exact normal_patch hp hc (A n) fun L =>
    Ten.irregular hg (Ten.T_bounds hg.1) hp (strip_measurable L) (strip_sub L)

theorem ten_normal (hg : Ten.governs r p) (hp : 1 < p) (hc : 0 ≤ c) :
    NormalTest p c (Ten.B r) := by
  intro S hS hs
  refine (normal_integral hg hp hc hS hs).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [(invoice_eq hg.1 hS hs k).2]

end JointEntropy.Grid.Dec
