import JointEntropy.CompFiniteSort
import JointEntropy.PairSort

/-! Lift a finite defect bound to measurable families with finitely many
distinct rows. The multiplier is applied to each label's actual row mass,
not the number of different labels. -/
noncomputable section
namespace JointEntropy.Comp
open MeasureTheory Set
open scoped Classical

variable {U : Set ℝ} {F : Set ℝ → ℝ}

private def rowsPull {ι : Type*} (U : Set ℝ) (label : ℝ → ι) (S : Finset ι) : Set ℝ :=
  {y | y ∈ U ∧ label y ∈ S}

private theorem rowsPull_marginal {ι : Type*} [DecidableEq ι] {label : ℝ → ι}
    {μ : ℝ} (hmeas : ∀ S, MeasurableSet (rowsPull U label S))
    (hm : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U →
      F A + F B ≤ F (A ∪ B) + F (A ∩ B) + μ * volume.real (A \ B))
    (A B : Finset ι) (i : ι) (hab : A ⊆ B) (hi : i ∉ B) :
    F (rowsPull U label (insert i A)) - F (rowsPull U label A) ≤
      F (rowsPull U label (insert i B)) - F (rowsPull U label B) +
        μ * volume.real (rowsPull U label {i}) := by
  let P := rowsPull U label
  have hsub (S : Finset ι) : P S ⊆ U := fun _ hy => hy.1
  have hu : P (insert i A) ∪ P B = P (insert i B) := by
    ext y
    simp only [P, rowsPull, mem_union, mem_ofPred_eq, Finset.mem_insert]
    have he : label y ∈ A → label y ∈ B := fun ha => hab ha
    tauto
  have he : P (insert i A) ∩ P B = P A := by
    ext y
    simp only [P, rowsPull, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert]
    have ha : label y ∈ A → label y ∈ B := fun h => hab h
    have hb : label y = i → label y ∉ B := fun h => h.symm ▸ hi
    tauto
  have hd : P (insert i A) \ P B = P {i} := by
    ext y
    simp only [P, rowsPull, mem_sdiff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    have ha : label y ∈ A → label y ∈ B := fun h => hab h
    have hb : label y = i → label y ∉ B := fun h => h.symm ▸ hi
    tauto
  have h := hm (P (insert i A)) (P B) (hmeas _) (hmeas _) (hsub _) (hsub _)
  rw [hu, he, hd] at h
  change F (P (insert i A)) - F (P A) ≤ F (P (insert i B)) - F (P B) + μ * volume.real (P {i})
  linarith only [h]

private theorem rowsPull_integral {ι : Type*} [Fintype ι] (label : ℝ → ι)
    (hU : MeasurableSet U) (hu : volume U ≠ ⊤)
    (hmeas : ∀ S, MeasurableSet (rowsPull U label S)) (d : ι → ℝ) :
    (∫ y in U, d (label y)) = ∑ j, volume.real (rowsPull U label {j}) * d j := by
  let f (j : ι) := (rowsPull U label {j}).indicator (fun _ => d j)
  have hi (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) : Integrable (f j) volume := by
    refine (integrable_indicator_iff (hmeas _)).mpr (integrableOn_const ?_)
    exact measure_ne_top_of_subset (fun _ hy => hy.1) hu
  have he (y : ℝ) : U.indicator (fun y => d (label y)) y = ∑ j, f j y := by
    rw [Finset.sum_eq_single (label y)]
    · simp [f, rowsPull, Set.indicator]
    · intro j _ hj
      apply indicator_of_notMem
      exact fun hy => hj (Finset.mem_singleton.mp hy.2).symm
    · simp
  rw [← integral_indicator hU]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ hi]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [integral_indicator_const _ (hmeas _), smul_eq_mul]

/-- Finite-range compression with a directed defect. At each label the
defect is incurred only on the original section outside its packed row.
The integral uses the original, unnormalized base measure. -/
theorem paired_rows {I : ℝ → Set ℝ} {R μ : ℝ}
    (hμ : 0 ≤ μ) (hU : MeasurableSet U) (hu : volume U ≠ ⊤)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (h0 : F ∅ = 0)
    (hm : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ U → B ⊆ U →
      F A + F B ≤ F (A ∪ B) + F (A ∩ B) + μ * volume.real (A \ B)) :
    (∫ x, F (transverse U I x)) ≤ (∫ x, F (transverse U (bottomRows I) x)) +
      μ * (∫ y in U, volume.real (I y \ bottomRows I y)) := by
  let := hf.fintype
  let label : ℝ → range I := fun y => ⟨I y, mem_range_self y⟩
  let J : range I → Set ℝ := fun j => j.val
  let pull := rowsPull U label
  have hmeas (S : Finset (range I)) : MeasurableSet (pull S) := by
    have he : pull S = U ∩ ⋃ j ∈ S, {y | I y = j.val} := by
      ext y
      simp only [pull, rowsPull, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      refine and_congr_right fun _ => ⟨fun hy => ⟨label y, hy, rfl⟩, ?_⟩
      rintro ⟨j, hj, he⟩
      exact (show label y = j from Subtype.ext he).symm ▸ hj
    rw [he]
    exact hU.inter (S.measurableSet_biUnion fun _ _ => finite_row_fiber hI hf _)
  have hpull0 : F (pull ∅) = 0 := by simpa [pull, rowsPull] using h0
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
  let b (j : range I) := μ * volume.real (pull {j})
  let d (j : range I) := volume.real (J j \ packedRows J j)
  have herr : (∑ j, d j * b j) = μ * (∫ y in U, volume.real (I y \ bottomRows I y)) := by
    change _ = μ * (∫ y in U, d (label y))
    rw [rowsPull_integral label hU hu hmeas d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold b pull; ring
  have h := paired_sort (I := J) (fun S => F (pull S)) b hpull0
    (fun _ => mul_nonneg hμ measureReal_nonneg) (rowsPull_marginal hmeas hm)
    (fun j => (hj j).1) (fun j => measure_ne_top_of_subset (hj j).2 measure_Ioo_lt_top.ne)
  simp_rw [he, he'] at h
  exact h.trans_eq (congrArg (_ + ·) herr)

end JointEntropy.Comp
