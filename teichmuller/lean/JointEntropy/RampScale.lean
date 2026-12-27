import JointEntropy.RampDefs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaling the clipped grid to the unit cube

All cells are clipped at the same physical length t before a common
dilation. No cellwise translation or rounding of the cut is used.
-/
noncomputable section
open MeasureTheory Set Function
open scoped Pointwise
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {t : ℝ} {x y : Cell d m} {z : Pt d}

def shrinkBox (x : Cell d m) (t : ℝ) : Set (Pt d) :=
  univ.pi (fun k => dilation t⁻¹ (span (x k) t))

def shrinkRegion (D : Set (Cell d m)) (t : ℝ) : Set (Pt d) :=
  ⋃ x ∈ D, shrinkBox x t

theorem shrink_box_meas (x : Cell d m) (t : ℝ) : MeasurableSet (shrinkBox x t) :=
  MeasurableSet.univ_pi fun j => (measurable_id'.div_const (t⁻¹))
    ((segment_measurable (x j)).inter measurableSet_Ioo)

theorem shrink_region_meas (D : Set (Cell d m)) (t : ℝ) :
    MeasurableSet (shrinkRegion D t) :=
  MeasurableSet.biUnion (Set.to_countable _) fun x _ => shrink_box_meas x t

theorem mem_shrinkRegion {D : Set (Cell d m)} :
    z ∈ shrinkRegion D t ↔ ∃ x ∈ D, z ∈ shrinkBox x t := by
  simp [shrinkRegion]

theorem mem_shrinkBox :
    z ∈ shrinkBox x t ↔ ∀ j, t * z j ∈ segment (x j) ∧ t * z j ∈ Ioo 0 t := by
  simp only [shrinkBox, mem_univ_pi, dilation, mem_ofPred_eq, div_inv_eq_mul, span, mem_inter_iff]
  simp only [mul_comm t]

theorem shrink_sub (D : Set (Cell d m)) (ht : 0 < t) : shrinkRegion D t ⊆ unit d := by
  intro z hz
  obtain ⟨x, _, hx⟩ := mem_shrinkRegion.mp hz
  intro j _
  obtain ⟨hl, hu⟩ := (mem_shrinkBox.mp hx j).2
  exact ⟨(mul_lt_mul_iff_right₀ ht).mp (by simpa using hl),
    (mul_lt_mul_iff_right₀ ht).mp (by simpa using hu)⟩

theorem shrink_disjoint (_ht : 0 < t) (h : x ≠ y) : Disjoint (shrinkBox x t) (shrinkBox y t) := by
  refine Set.disjoint_left.mpr fun z hx hy => h ?_
  exact funext fun j => by_contra fun hne => Set.disjoint_left.mp (segment_disjoint hne)
    (mem_shrinkBox.mp hx j).1 (mem_shrinkBox.mp hy j).1

/-- The base cell x need not belong to D. Agreement in all coordinates
other than k is forced by the disjoint open grid segments. -/
theorem shrink_fiber (D : Set (Cell d m)) (_ht : 0 < t) (k : Fin d)
    {x : Cell d m} {z : Pt d} (h : z ∈ shrinkBox x t) :
    fiber (shrinkRegion D t) k z = dilation t⁻¹ (cut (line D k x) t) := by
  ext r
  change update z k r ∈ shrinkRegion D t ↔ r / t⁻¹ ∈ cut (line D k x) t
  rw [mem_shrinkRegion, div_inv_eq_mul, mul_comm r, cut, mem_inter_iff, mem_strip]
  constructor
  · rintro ⟨y, hy, hw⟩
    have he : update x k (y k) = y := by
      funext j
      by_cases hj : j = k
      · subst j
        rw [update_self]
      rw [update_of_ne hj]
      have hj' := (mem_shrinkBox.mp hw j).1
      rw [update_of_ne hj] at hj'
      exact by_contra fun hne => Set.disjoint_left.mp (segment_disjoint hne)
        (mem_shrinkBox.mp h j).1 hj'
    have hk := mem_shrinkBox.mp hw k
    rw [update_self] at hk
    refine ⟨⟨y k, ?_, hk.1⟩, hk.2⟩
    change update x k (y k) ∈ D
    rwa [he]
  · rintro ⟨⟨i, hi, hr⟩, ht⟩
    refine ⟨update x k i, hi, mem_shrinkBox.mpr ?_⟩
    intro j
    by_cases hj : j = k
    · subst j
      rw [update_self, update_self]
      exact ⟨hr, ht⟩
    rw [update_of_ne hj, update_of_ne hj]
    exact mem_shrinkBox.mp h j

theorem shrink_box_eq (ht : 0 < t) (x : Cell d m) :
    shrinkBox x t = t⁻¹ • productBox x t := by
  ext z
  rw [mem_inv_smul_set_iff₀ ht.ne', mem_shrinkBox, productBox, mem_univ_pi]
  rfl

/-- The physical integral scales by t^d. The change-of-variables identity
also holds without an integrability hypothesis, including when d = 0. -/
theorem shrink_integral (ht : 0 < t) (x : Cell d m) (g : Pt d → ℝ) :
    (∫ y in productBox x t, g (fun j => y j/t)) =
      t^d * ∫ u in shrinkBox x t, g u := by
  have he (y : Pt d) : (fun j => y j/t) = t⁻¹ • y := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  simp_rw [he]
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ (inv_pos.mpr ht), shrink_box_eq ht x,
    inv_pow, inv_inv, smul_eq_mul]
  simp only [Pt, Module.finrank_pi, Fintype.card_fin]

end JointEntropy.Grid.Ramp
end
