import JointEntropy.CompressSort
import JointEntropy.CompDefs

/-!
Lift finite labelled compression to a measurable row parameter. The labels
are distinct rows of I, not individual y values. Membership in a row is
tested at separating points, so no measurable singleton assumption on the
space of sets, or measurability of the label map, is required.
-/
noncomputable section
namespace JointEntropy.Comp
open MeasureTheory Set

variable {I : ℝ → Set ℝ} {U : Set ℝ} {R : ℝ} {F : Set ℝ → ℝ}

/-- The original graph distinguishes finitely many different rows by
measurable tests, including when the rows differ at a single point. -/
theorem finite_row_fiber
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) (A : Set ℝ) : MeasurableSet {y | I y = A} := by
  classical
  let := hf.fintype
  have sep (B : range I) : ∃ x : ℝ, (x ∈ B.val ↔ x ∈ A) → B.val = A := by
    by_cases h : B.val = A
    · exact ⟨0, fun _ => h⟩
    have hn : ¬ ∀ x, x ∈ B.val ↔ x ∈ A := fun hx => h (Set.ext hx)
    obtain ⟨x, hx⟩ := not_forall.mp hn
    exact ⟨x, fun he => (hx he).elim⟩
  choose x hx using sep
  have he : {y | I y = A} = ⋂ B : range I, {y | x B ∈ I y ↔ x B ∈ A} := by
    ext y
    rw [mem_iInter]
    constructor
    · intro hy B
      exact (show I y = A from hy) ▸ Iff.rfl
    · intro hy
      exact hx ⟨I y, mem_range_self y⟩ (hy _)
  rw [he]
  apply MeasurableSet.iInter
  intro B
  have hm : MeasurableSet {y | x B ∈ I y} := measurable_prodMk_right hI
  by_cases h : x B ∈ A
  · simpa only [h, iff_true] using hm
  · simpa only [h, iff_false] using! hm.compl

/-- The full finite-range comparison, including absolute integrability.
No regularity assumption on F is needed beyond the finite Boolean lattice. -/
theorem finite_sort_data (hU : MeasurableSet U)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (h0 : F ∅ = 0)
    (hm : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U →
      F A + F B ≤ F (A ∪ B) + F (A ∩ B)) :
    Integrable (fun x => F (transverse U I x)) volume ∧
    Integrable (fun x => F (transverse U (bottomRows I) x)) volume ∧
    (∫ x, F (transverse U I x)) ≤ ∫ x, F (transverse U (bottomRows I) x) := by
  classical
  let := hf.fintype
  let label : ℝ → range I := fun y => ⟨I y, mem_range_self y⟩
  let J : range I → Set ℝ := fun j => j.val
  let pull (S : Finset (range I)) : Set ℝ := {y | y ∈ U ∧ label y ∈ S}
  have hmeas (S : Finset (range I)) : MeasurableSet (pull S) := by
    have he : pull S = U ∩ ⋃ j ∈ S, {y | I y = j.val} := by
      ext y
      simp only [pull, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      refine and_congr_right fun _ => ⟨fun hy => ⟨label y, hy, rfl⟩, ?_⟩
      rintro ⟨j, hj, he⟩
      exact (show label y = j from Subtype.ext he).symm ▸ hj
    rw [he]
    exact hU.inter (S.measurableSet_biUnion fun _ _ => finite_row_fiber hI hf _)
  have hsub (S : Finset (range I)) : pull S ⊆ U := fun _ hy => hy.1
  have hpull0 : F (pull ∅) = 0 := by simpa [pull] using h0
  have hpull (A B : Finset (range I)) :
      F (pull A) + F (pull B) ≤ F (pull (A ∪ B)) + F (pull (A ∩ B)) := by
    have hu : pull (A ∪ B) = pull A ∪ pull B := by
      ext y
      simp [pull, and_or_left]
    have hi : pull (A ∩ B) = pull A ∩ pull B := by
      ext y
      simp [pull, and_assoc, and_left_comm]
    rw [hu, hi]
    exact hm _ _ (hmeas A) (hmeas B) (hsub A) (hsub B)
  have hj (j : range I) : MeasurableSet (J j) ∧ J j ⊆ Ioo 0 R := by
    obtain ⟨y, hy⟩ := j.property
    change MeasurableSet j.val ∧ j.val ⊆ Ioo 0 R
    rw [← hy]
    exact ⟨measurable_prodMk_left hI, hs y⟩
  have he (x : ℝ) : pull (activeRows J x) = transverse U I x := by
    ext y
    exact and_congr_right fun _ => mem_activeRows
  have he' (x : ℝ) : pull (activeRows (packedRows J) x) = transverse U (bottomRows I) x := by
    ext y
    exact and_congr_right fun _ => mem_activeRows
  have h := compress_sort (fun S => F (pull S)) hpull0 hpull
    (fun j => (hj j).1) (fun j => (hj j).2)
  simp_rw [he, he'] at h
  exact h

theorem finite_sort (hU : MeasurableSet U)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (h0 : F ∅ = 0)
    (hm : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U →
      F A + F B ≤ F (A ∪ B) + F (A ∩ B)) :
    (∫ x, F (transverse U I x)) ≤ ∫ x, F (transverse U (bottomRows I) x) :=
  (finite_sort_data hU hI hs hf h0 hm).2.2

end JointEntropy.Comp
