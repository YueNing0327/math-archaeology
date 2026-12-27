import JointEntropy.SiteAccount
import JointEntropy.SiteDirect
import JointEntropy.SiteLaw

open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Site
open JointEntropy.Cross
variable {d m : ℕ} {p : ℝ} {c : Pt d} {S : Set (Pt d)}

theorem score_le [NeZero m] (hp : 1<p) (hc : 0≤c) (A : Set (Cell d m)) :
    weightSum (surplus p c) A ≤ ∑ k, qHat p c k * charge (direct p) k A := by
  refine sub_nonpos.mp (upper_reduction
    (score_step (surplus_mono hp hc) (fun i => (qHat_bounds hp hc i).1) (law hp))
    (fun B hu => ?_) A)
  have he (k : Fin d) : charge (direct p) k B = charge (premium p) k B :=
    Finset.sum_congr rfl fun x _ => direct_upper hp (upper_line hu k x)
  simpa only [score, he] using upper_score hp hc hu

theorem patch [NeZero m] (hp : 1 < p) (hc : 0 ≤ c) (A : Set (Cell d m)) :
    (∫ x in region A, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * account p (region A) k := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp hc).sub continuous_const
  apply le_of_mul_le_mul_left _ (pow_pos hm d)
  rw [← region_avg A hg, ← show surplus p c = (fun x : Cell d m =>
      avg x (fun y => gMean p c - disc p (powerSum p c y))) from funext (surplus_avg hp hc),
    Finset.mul_sum]
  refine le_trans (score_le hp hc A) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [mul_left_comm, account, sum_unit_cells, charge]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => direct_angle hp _)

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

theorem normal_integral (hp : 1<p)
    (hc : 0 ≤ c) (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * account p S k := by
  obtain ⟨m,A,hm,hconv⟩ := grid_approx hS hs
  have hh (n : ℕ) := region_measurable (A n)
  have hsub (n : ℕ) := region_sub (A n)
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp hc).sub continuous_const
  have hl := physical_limit (unit_measurable d) (unit_integrable hg) hh hsub hS hconv
  have hi := tendsto_finsetSum Finset.univ fun k _ =>
    (account_limit hp hh hsub hS hs hconv k).const_mul (qHat p c k)
  refine le_of_tendsto_of_tendsto hl hi (.of_forall fun n => ?_)
  have : NeZero (m n) := ⟨hm n⟩
  exact patch hp hc (A n)

end JointEntropy.Grid.Site
