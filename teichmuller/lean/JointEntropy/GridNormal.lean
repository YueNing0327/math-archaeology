import JointEntropy.GridNormalPatch
import JointEntropy.GridApprox
import JointEntropy.GridInvoice
import JointEntropy.GridInvoiceLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual normal test on arbitrary measurable patches. The number
of other coordinates is independent of the target dimension; in
particular the theorem applies unchanged to every merged row. -/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid
variable {d r : ℕ} {p : ℝ} {c : Pt d} {S : Set (Pt d)}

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

theorem normal_integral (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (Teichmuller.R (r+2)))
    (hc : 0 ≤ c) (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * invoice (midB r) S k := by
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨m,A,hm,hconv⟩ := grid_approx hS hs
  have hh (n : ℕ) := region_measurable (A n)
  have hsub (n : ℕ) := region_sub (A n)
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp.1 hc).sub continuous_const
  have hl := physical_limit (unit_measurable d) (unit_integrable hg) hh hsub hS hconv
  have hi := tendsto_finsetSum Finset.univ fun k _ =>
    (invoice_limit hr' hh hsub hS hs hconv k).const_mul (qHat p c k)
  refine le_of_tendsto_of_tendsto hl hi (.of_forall fun n => ?_)
  have : NeZero (m n) := ⟨hm n⟩
  exact normal_patch hp.1 hc (A n) (mid_line hr hp)

/-- (N) in the normalization a_self = 1. No upward-closure requirement
on S, and no loss in the coefficient qHat. -/
theorem mid_normal (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (Teichmuller.R (r+2)))
    (hc : 0 ≤ c) : NormalTest p c (midB r) := by
  intro S hS hs
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  refine (normal_integral hr hp hc hS hs).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [(invoice_eq hr' hS hs k).2]

end JointEntropy.Grid

