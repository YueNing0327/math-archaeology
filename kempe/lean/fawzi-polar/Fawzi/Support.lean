import Fawzi.Common
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-! Real support functions and the actual topological boundary of the polar.
No convexity, smoothness, or uniqueness of a support point is required. -/

open Filter Topology

namespace Fawzi
variable {ι : Type} [Fintype ι] {S : Set (ι → ℝ)}

theorem support_attained (hS : IsCompact S) (hne : S.Nonempty) (y : ι → ℝ) :
    ∃ x ∈ S, dotProduct y x = support S y :=
  (hS.image (f := fun x => dotProduct y x)
    (continuous_const.dotProduct continuous_id)).sSup_mem (hne.image _)

theorem dotProduct_le_support (hS : IsCompact S) (y : ι → ℝ) {x : ι → ℝ} (hx : x ∈ S) :
    dotProduct y x ≤ support S y :=
  le_csSup (hS.image (f := fun v => dotProduct y v)
    (continuous_const.dotProduct continuous_id)).bddAbove ⟨x, hx, rfl⟩

theorem continuous_support (hS : IsCompact S) (_hne : S.Nonempty) :
    Continuous (support S) :=
  hS.continuous_sSup (f := fun y x => dotProduct y x)
    (continuous_fst.dotProduct continuous_snd)

theorem mem_polar_iff (hS : IsCompact S) (hne : S.Nonempty) {y : ι → ℝ} :
    y ∈ polar S ↔ support S y ≤ 1 := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := support_attained hS hne y
    rw [← hxy]
    exact hy x hx
  · exact fun hy _ hx => (dotProduct_le_support hS y hx).trans hy

theorem frontier_polar_of_contact {y x : ι → ℝ} (hy : y ∈ polar S)
    (hx : x ∈ S) (hxy : dotProduct y x = 1) : y ∈ frontier (polar S) := by
  refine ⟨subset_closure hy, fun hi => ?_⟩
  have hc : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
  have he : ∀ᶠ t in 𝓝[>] (1 : ℝ), t • y ∈ polar S := by
    exact (hc.continuousWithinAt.preimage_mem_nhdsWithin
      (by simpa only [one_smul] using mem_interior_iff_mem_nhds.mp hi))
  obtain ⟨t, ht, hgt⟩ := (he.and self_mem_nhdsWithin).exists
  have hu := ht x hx
  rw [smul_dotProduct, hxy, smul_eq_mul, mul_one] at hu
  exact (not_le.mpr hgt) hu

theorem mem_frontier_polar_iff (hS : IsCompact S) (hne : S.Nonempty) {y : ι → ℝ} :
    y ∈ frontier (polar S) ↔ support S y = 1 := by
  constructor
  · intro hy
    have hc := continuous_support hS hne
    have he : polar S = {z | support S z ≤ 1} := Set.ext fun _ => mem_polar_iff hS hne
    have hp : IsClosed (polar S) := he.symm ▸ isClosed_le hc continuous_const
    refine le_antisymm ((mem_polar_iff hS hne).mp (hp.closure_eq ▸ hy.1)) ?_
    by_contra! hlt
    exact hy.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds hlt)
        fun z hz => (mem_polar_iff hS hne).mpr (le_of_lt hz)))
  · intro hy
    obtain ⟨x, hx, hxy⟩ := support_attained hS hne y
    exact frontier_polar_of_contact ((mem_polar_iff hS hne).mpr hy.le) hx (hxy.trans hy)

theorem normalize_mem_frontier_polar (hS : IsCompact S) (hne : S.Nonempty) {y : ι → ℝ}
    (hy : 0 < support S y) : (fun i => y i / support S y) ∈ frontier (polar S) := by
  obtain ⟨x, hx, hxy⟩ := support_attained hS hne y
  have hdiv (v : ι → ℝ) :
      dotProduct (fun i => y i / support S y) v = dotProduct y v / support S y := by
    simp only [dotProduct, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  refine frontier_polar_of_contact ?_ hx ?_
  · intro v hv
    rw [hdiv, div_le_iff₀ hy, one_mul]
    exact dotProduct_le_support hS y hv
  · rw [hdiv, hxy, div_self hy.ne']

end Fawzi
