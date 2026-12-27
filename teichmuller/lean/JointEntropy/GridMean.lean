import JointEntropy.GridMeanBoxes
import JointEntropy.GridUpdate
import JointEntropy.GridPrefix

/-! The open cells lose only coordinate hyperplanes. The equality below
uses their physical volumes, not point samples of the integrand. -/

open MeasureTheory Set Function
namespace JointEntropy.Grid

theorem box_cover (d m : ℕ) [NeZero m] :
    (⋃ x : Cell d m, box x) =ᵐ[volume] unit d := by
  have hall : IsUpperSet (univ : Set (Fin m)) := fun _ _ _ _ => mem_univ _
  have hfrac : frac (univ : Set (Fin m)) = 1 := by
    simp [frac]
  have hs : strip (univ : Set (Fin m)) =ᵐ[volume] Ioo 0 1 := by
    simpa only [hfrac, sub_self] using strip_upper hall
  have hcoord (k : Fin d) :
      ∀ᵐ u : Pt d ∂volume, u k ∈ strip (univ : Set (Fin m)) ↔ u k ∈ Ioo 0 1 := by
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (volume : Measure ℝ)) (i := k)).eventually hs
  filter_upwards [ae_all_iff.mpr hcoord] with u hu
  constructor
  · rintro h
    obtain ⟨x, hx⟩ := mem_iUnion.mp h
    exact box_sub_unit x hx
  · intro h
    have he : ∀ k : Fin d, ∃ i : Fin m, u k ∈ segment i := by
      intro k
      obtain ⟨i, _, hi⟩ := mem_strip.mp ((hu k).mpr (h k (mem_univ _)))
      exact ⟨i,hi⟩
    choose x hx using he
    exact mem_iUnion.mpr ⟨x, fun k _ => hx k⟩

theorem mean_sum {d : ℕ} (m : ℕ) [NeZero m] {f : Pt d → ℝ} (hf : Continuous f) :
    (∑ x : Cell d m, avg x f) = (m:ℝ)^d * ∫ u in unit d, f u := by
  have hdis : Pairwise (Disjoint on (box : Cell d m → Set (Pt d))) :=
    fun _ _ h => box_disjoint h
  simp_rw [avg_eq_box]
  rw [← Finset.mul_sum, ← setIntegral_congr_set (box_cover d m),
    integral_iUnion_fintype box_measurable hdis
      (fun x => (unit_integrable hf).mono_set (box_sub_unit x))]

end JointEntropy.Grid
