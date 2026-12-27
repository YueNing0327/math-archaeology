import JointEntropy.GridBox
import JointEntropy.GridMean
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Thickening

/-! Approximation of a measurable part of the unit face by unions of
actual open grid boxes. Cell boundaries are discarded only modulo null
sets. The sequence converges eventually pointwise almost everywhere. -/
open MeasureTheory Set Filter
open scoped ENNReal symmDiff
namespace JointEntropy.Grid

variable {d : ℕ} {S : Set (Pt d)}

private theorem dist_lt_mesh {m : ℕ} [NeZero m] {u v : Pt d} {x : Cell d m}
    (hu : u ∈ box x) (hv : v ∈ box x) :
    dist u v < 1 / (m : ℝ) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  apply (dist_pi_lt_iff (by positivity)).mpr
  intro k
  have hu' := hu k (mem_univ _)
  have hv' := hv k (mem_univ _)
  simp only [segment, mem_Ioo, add_div] at hu' hv'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hu'.1, hu'.2, hv'.1, hv'.2]

/-- A finite union of boxes lying inside U and covering K up to grid walls. -/
private theorem grid_sandwich {K U : Set (Pt d)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hKs : K ⊆ unit d) :
    ∃ (m : ℕ) (A : Set (Cell d m)), m ≠ 0 ∧ K ≤ᵐ[volume] region A ∧ region A ⊆ U := by
  obtain ⟨δ, hδ, hd⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let A := {x : Cell d (n+1) | ∃ v ∈ K, v ∈ box x}
  refine ⟨n+1, A, Nat.succ_ne_zero _, ?_, ?_⟩
  · filter_upwards [(region_univ (d := d) (m := n+1)).mem_iff] with u hu
    intro huk
    obtain ⟨x, _, hx⟩ := mem_region.mp (hu.mpr (hKs huk))
    exact mem_region.mpr ⟨x, ⟨u, huk, hx⟩, hx⟩
  · intro u hu
    obtain ⟨x, ⟨v, hv, hvx⟩, hux⟩ := mem_region.mp hu
    exact hd (Metric.mem_thickening_iff.mpr
      ⟨v, hv, (dist_lt_mesh hux hvx).trans (by simpa only [Nat.cast_succ] using hn)⟩)

/-- Any positive error tolerance can be met with one common subdivision
count for all coordinates, even if the boundary of S has positive measure. -/
theorem grid_approx_measure (hS : MeasurableSet S) (hs : S ⊆ unit d)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (m : ℕ) (A : Set (Cell d m)), m ≠ 0 ∧ volume (region A ∆ S) ≤ ε := by
  have hfin : volume S ≠ ∞ := measure_ne_top_of_subset hs (by rw [unit_volume]; simp)
  have he := (ENNReal.half_pos hε).ne'
  obtain ⟨K, hKS, hK, hsmall⟩ := hS.exists_isCompact_sdiff_lt hfin he
  obtain ⟨U, hSU, hU, _, hlarge⟩ := hS.exists_isOpen_sdiff_lt hfin he
  obtain ⟨m, A, hm, hleft, hright⟩ :=
    grid_sandwich hK hU (hKS.trans hSU) (hKS.trans hs)
  have hsub : region A ∆ S ≤ᵐ[volume] (U \ S) ∪ (S \ K) := by
    filter_upwards [hleft] with u hu
    rintro (⟨hm, hns⟩ | ⟨hms, hn⟩)
    · exact Or.inl ⟨hright hm, hns⟩
    · exact Or.inr ⟨hms, mt hu hn⟩
  refine ⟨m, A, hm, (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)⟩
  exact (add_le_add hlarge.le hsmall.le).trans_eq (ENNReal.add_halves ε)

theorem grid_approx (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    ∃ (m : ℕ → ℕ) (A : ∀ n, Set (Cell d (m n))), (∀ n, m n ≠ 0) ∧
      ∀ᵐ x : Pt d, ∀ᶠ n in atTop, (x ∈ region (A n) ↔ x ∈ S) := by
  have h (n : ℕ) := grid_approx_measure hS hs
    (ε := (2 : ℝ≥0∞)⁻¹ ^ n) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  choose m A hm hdiff using h
  have hsum : ∑' n, volume (region (A n) ∆ S) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num) (tsum_le_tsum hdiff)
  refine ⟨m, A, hm, ?_⟩
  filter_upwards [ae_eventually_notMem (s := fun n => region (A n) ∆ S) hsum] with x hx
  filter_upwards [hx] with n hn
  exact ⟨fun h => by_contra fun h' => hn (Or.inl ⟨h, h'⟩),
    fun h => by_contra fun h' => hn (Or.inr ⟨h, h'⟩)⟩

end JointEntropy.Grid

