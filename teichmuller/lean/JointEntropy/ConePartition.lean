import JointEntropy.AngularDefs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {s : Point n}

private theorem scaled_hyperplane_ae {i j : Fin n} (hij : i ≠ j) {u : ℝ}
    (hu : 0 < u) (v : ℝ) :
    ∀ᵐ x : Point n, u * x i ≠ v * x j := by
  let L : Point n →ₗ[ℝ] ℝ := u • LinearMap.proj i - v • LinearMap.proj j
  have hproper : L.ker ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    have he : L (Pi.single i 1) = 0 := by rw [h]; rfl
    change u * ((Pi.single i 1 : Point n) i) - v * ((Pi.single i 1 : Point n) j) = 0 at he
    simp [hij.symm, hu.ne'] at he
  apply ae_iff.mpr
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume L.ker hproper)
  intro x hx
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (not_not.mp hx))

/-- For distinct indices, the equality of the two normalized absolute
coordinates is contained in a pair of proper linear hyperplanes. -/
theorem scaleAt_ae_ne (hs : ∀ i, 0 < s i) {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x, scaleAt s i x ≠ scaleAt s j x := by
  filter_upwards [scaled_hyperplane_ae hij (hs j) (s i),
    scaled_hyperplane_ae hij (hs j) (-s i)] with x h₁ h₂
  intro h
  have he : |s j * x i| = |s i * x j| := by
    rw [abs_mul, abs_mul, abs_of_pos (hs i), abs_of_pos (hs j)]
    simpa only [mul_comm] using (div_eq_div_iff (hs i).ne' (hs j).ne').mp h
  rcases abs_eq_abs.mp he with h' | h'
  · exact h₁ h'
  · exact h₂ (by simpa only [neg_mul] using h')

theorem cone_isOpen (s : Point n) (k : Fin n) : IsOpen (cone s k) := by
  have he : cone s k = ⋂ j ∈ Finset.univ.erase k,
      {x | scaleAt s j x < scaleAt s k x} := by
    ext x
    simp [cone]
  rw [he]
  apply isOpen_biInter_finset
  intro j _
  exact isOpen_lt (show Continuous (scaleAt s j) by unfold scaleAt; fun_prop)
    (show Continuous (scaleAt s k) by unfold scaleAt; fun_prop)

theorem cone_disjoint (s : Point n) : Pairwise (Disjoint on cone s) := by
  intro i j hij
  exact disjoint_left.mpr fun x hi hj => (hi j hij.symm).not_ge (hj i hij).le

theorem cone_cover_ae [NeZero n] (hs : ∀ i, 0 < s i) :
    ∀ᵐ x, x ∈ ⋃ k, cone s k := by
  have h : ∀ᵐ x, ∀ i j, i ≠ j → scaleAt s i x ≠ scaleAt s j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun hij => scaleAt_ae_ne hs hij
  filter_upwards [h] with x hx
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => scaleAt s i x) Finset.univ_nonempty
  exact mem_iUnion.mpr ⟨k, fun j hj =>
    lt_of_le_of_ne (hk j (Finset.mem_univ _)) (hx j k hj)⟩

/-- No measurability or integrability of f is needed here. -/
theorem cone_partition [NeZero n] (hs : ∀ i, 0 < s i) (f : Point n → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑ k, ∫⁻ x in cone s k, f x := by
  have he := lintegral_iUnion (μ := volume) (fun k => (cone_isOpen s k).measurableSet)
    (cone_disjoint s) f
  rw [Measure.restrict_eq_self_of_ae_mem (cone_cover_ae hs), tsum_fintype] at he
  exact he

/-- Every comparison radius is controlled by the coordinate that owns the cone. -/
theorem cone_radius_le {k : Fin n} {x : Point n}
    (hs : ∀ i, 0 < s i) (hx : x ∈ cone s k) (i : Fin n) :
    radius s i x ≤ s i * scaleAt s k x := by
  unfold radius
  apply mul_le_mul_of_nonneg_left _ (hs i).le
  apply Finset.sup'_le
  intro j _
  split
  · exact div_nonneg (abs_nonneg _) (hs k).le
  · rcases eq_or_ne j k with rfl | h
    · exact le_rfl
    · exact (hx j h).le

theorem cone_radius_eq {k i : Fin n} {x : Point n}
    (hs : ∀ i, 0 < s i) (hx : x ∈ cone s k) (hi : i ≠ k) :
    radius s i x = s i * scaleAt s k x := by
  refine le_antisymm (cone_radius_le hs hx i) ?_
  unfold radius
  apply mul_le_mul_of_nonneg_left _ (hs i).le
  simpa only [ite_eq_right hi.symm] using Finset.le_sup'
    (fun j => if j = i then (0:ℝ) else scaleAt s j x) (Finset.mem_univ k)

theorem cone_term_eq {a : Table n} {p : ℝ} {u : Point n → ℝ}
    {k : Fin n} {t : ℝ} {x : Point n}
    (hs : ∀ i, 0 < s i) (hx : x ∈ cone s k) (ht : x k = t) (i : Fin n) :
    angularTerm a p s u i x = faceTerm a p s u k t i x := by
  subst t
  by_cases hi : i = k
  · subst i
    have hr := cone_radius_le hs hx k
    rw [scaleAt, mul_div_cancel₀ _ (hs k).ne'] at hr
    simp [angularTerm, faceTerm, not_lt.mpr hr]
  · have he := cone_radius_eq hs hx hi
    have hlt : |x i| < radius s i x := by
      rw [he, mul_comm]
      exact (div_lt_iff₀ (hs i)).mp (hx i hi)
    have he' : radius s i x = faceSize s k (x k) i := by
      rw [he, mul_comm]
      rfl
    simp only [angularTerm, faceTerm, ite_eq_left hlt, ite_eq_right hi]
    rw [he']

end Teichmuller
