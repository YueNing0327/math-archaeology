import JointEntropy.HexNormalInvoice
import JointEntropy.GridNormalPatch
import JointEntropy.GridApprox

/-!
# Normal comparison at displacement 0.157

Keep the original grid premium on the left of the line test. On the right
only the six-dimensional price and the true 0.157 section height are used. Measurable
patches are obtained by the grid approximation theorem on the unit cube.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Six

variable {d m : ℕ} {p : ℝ} {c : Pt d} {S : Set (Pt d)}

theorem normal_patch [NeZero m] (hh : Hex.LineTest p) (hp : 1 < p) (hc : 0 ≤ c)
    (A : Set (Cell d m)) :
    (∫ x in region A, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * invoice (region A) k := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) :=
    continuous_const.sub (disc_power_continuous hp hc)
  apply le_of_mul_le_mul_left _ (pow_pos hm d)
  rw [← region_avg A hg, ← show surplus p c = (fun x : Cell d m =>
      avg x (fun y => gMean p c - disc p (powerSum p c y))) from funext (surplus_avg hp hc),
    Finset.mul_sum]
  refine (normal_score hp hc A).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_left_comm, invoice, sum_unit_cells (F := fun L => volume.real L * unitCost L)]
  apply mul_le_mul_of_nonneg_left _ (qHat_bounds hp hc k).1
  exact Finset.sum_le_sum fun x _ => hh _ (strip_measurable (line A k x)) (strip_sub _)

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

theorem normal_integral (hh : Hex.LineTest p) (hp : 1 < p) (hc : 0 ≤ c)
    (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * invoice S k := by
  obtain ⟨m,A,hm,hconv⟩ := grid_approx hS hs
  have hmeas (n : ℕ) := region_measurable (A n)
  have hsub (n : ℕ) := region_sub (A n)
  have hw : Continuous (fun x => gMean p c - disc p (powerSum p c x)) :=
    continuous_const.sub (disc_power_continuous hp hc)
  have hl := physical_limit (unit_measurable d) (unit_integrable hw) hmeas hsub hS hconv
  have hi := tendsto_finsetSum Finset.univ fun k _ =>
    (invoice_limit hmeas hsub hS hs hconv k).const_mul (qHat p c k)
  refine le_of_tendsto_of_tendsto hl hi (.of_forall fun n => ?_)
  have : NeZero (m n) := ⟨hm n⟩
  exact normal_patch hh hp hc (A n)

/-- No upper-set restriction remains on the physical patch. The result
holds in any face dimension and before relaxing qHat to the marginal. -/
theorem normal (hh : Hex.LineTest p) (hp : 1 < p) (hc : 0 ≤ c) :
    NormalTest p c := by
  intro S hS hs
  refine (normal_integral hh hp hc hS hs).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [(invoice_eq hS hs k).2]

/-- In particular no auxiliary line-test hypothesis remains up to and
including the critical six-dimensional rectangle exponent. -/
theorem normal_of_range (hp : p ∈ Ioc (1:ℝ) (Teichmuller.R 6)) (hc : 0 ≤ c) :
    NormalTest p c :=
  normal (Hex.line_test hp) hp.1 hc

end JointEntropy.Grid.Six
