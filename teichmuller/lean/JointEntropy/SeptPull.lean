import JointEntropy.SeptSuper
import JointEntropy.SeptMissing
import JointEntropy.SeptSort
import JointEntropy.PairFinish

/-! Direct pairing from the original rows to the shorter first rows.
The defect of each label is weighted by the measure of its full fiber.
The construction also applies to rows of zero length. -/

namespace JointEntropy.Sept
open MeasureTheory Set
open scoped Classical

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R q : ℝ}

private theorem pull_rows (F : Set ℝ → ℝ) (d : Set ℝ → ℝ)
    (hU : MeasurableSet U) (hu : volume U ≠ ⊤)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (h0 : F ∅ = 0)
    (hstep : ∀ {A B C X : Set ℝ}, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      A ⊆ B → Disjoint B C → B ∪ C ⊆ U → MeasurableSet X → X ⊆ Ioo 0 R →
      (∀ y ∈ C, I y = X) →
      volume.real (X \ Ioo 0 (firstHeight X))*(F (A ∪ C)-F A) ≤
        volume.real (Ioo 0 (firstHeight X) \ X)*(F (B ∪ C)-F B) + d X*volume.real C) :
    (∫ x, F (transverse U I x)) ≤ (∫ x, F (transverse U (firstRows I) x)) +
      ∫ y in U, d (I y) := by
  let := hf.fintype
  let label : ℝ → range I := fun y => ⟨I y, mem_range_self y⟩
  let J : range I → Set ℝ := fun j => j.val
  let pull (S : Finset (range I)) := {y | y ∈ U ∧ label y ∈ S}
  have hmeas (S : Finset (range I)) : MeasurableSet (pull S) := by
    have he : pull S = U ∩ ⋃ j ∈ S, {y | I y = j.val} := by
      ext y
      simp only [pull, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      refine and_congr_right fun _ => ⟨fun hy => ⟨label y, hy, rfl⟩, ?_⟩
      rintro ⟨j, hj, he⟩
      exact (show label y = j from Subtype.ext he).symm ▸ hj
    rw [he]
    exact hU.inter (S.measurableSet_biUnion fun _ _ => Comp.finite_row_fiber hI hf _)
  have hpull0 : F (pull ∅) = 0 := by simpa [pull] using h0
  have hj (j : range I) : MeasurableSet (J j) ∧ J j ⊆ Ioo 0 R := by
    obtain ⟨y, hy⟩ := j.property
    change MeasurableSet j.val ∧ j.val ⊆ Ioo 0 R
    rw [← hy]
    exact ⟨measurable_prodMk_left hI, hs y⟩
  have he (x : ℝ) : pull (activeRows J x) = transverse U I x := by
    ext y
    exact and_congr_right fun _ => mem_activeRows
  have he' (x : ℝ) : pull (activeRows (firstRows J) x) = transverse U (firstRows I) x := by
    ext y
    exact and_congr_right fun _ => mem_activeRows
  let cell (j : range I) := pull {j}
  let b (j : range I) := volume.real (cell j) * d (J j)
  have herr : (∑ j, b j) = ∫ y in U, d (I y) := by
    have h := linear_price_integral (I := cell) (fun j => d (J j)) (fun j => hmeas {j})
      (fun _ => measure_ne_top_of_subset (fun _ hy => hy.1) hu)
    refine h.symm.trans ?_
    rw [← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards with y
    have hc : activeRows cell y = if y ∈ U then {label y} else ∅ := by
      by_cases hy : y ∈ U <;> ext j <;> simp [cell, pull, hy, eq_comm]
    rw [hc]
    by_cases hy : y ∈ U <;> simp [hy, J, label]
  have hlen (j : range I) : firstRows J j = Ioo 0 (volume.real (firstRows J j)) := by
    have hh := missing (hj j).1 (hj j).2
    have hp : 0 ≤ firstHeight (J j) := hh.2.2.1.trans hh.2.2.2.1
    rw [firstRows, Real.volume_real_Ioo_of_le hp, sub_zero]
  have hi (S : Finset (range I)) (i : range I) : pull (insert i S) = pull S ∪ cell i := by
    ext y
    simp only [cell, pull, mem_union, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    tauto
  suffices h : (∫ x, F (pull (activeRows J x))) ≤
      (∫ x, F (pull (activeRows (firstRows J) x))) + ∑ j, b j by
    simp_rw [he, he', herr] at h
    exact h
  refine unequal_sort (I := J) (J := firstRows J) (fun S => F (pull S)) b hpull0 ?_
    (fun j => (hj j).1) (fun j => measure_ne_top_of_subset (hj j).2 measure_Ioo_lt_top.ne) hlen
  intro A B i hab hnot
  have hAB : pull A ⊆ pull B := fun _ hy => ⟨hy.1, hab hy.2⟩
  have hdis : Disjoint (pull B) (cell i) := by
    refine disjoint_left.mpr fun y hy hz => hnot ?_
    exact (Finset.mem_singleton.mp hz.2) ▸ hy.2
  have hsub : pull B ∪ cell i ⊆ U := union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)
  have hsame : ∀ y ∈ cell i, I y = J i :=
    fun _ hy => congrArg J (Finset.mem_singleton.mp hy.2)
  rw [hi, hi, show b i = d (J i) * volume.real (cell i) from mul_comm _ _]
  exact hstep (hmeas A) (hmeas B) (hmeas {i}) hAB hdis hsub (hj i).1 (hj i).2 hsame

/-- Seven-dimensional direct compression with a single charge on each row.
Both mismatches are retained until the comparison of the two backgrounds. -/
theorem direct_rows (hq : admissible q) (hU : MeasurableSet U) (hlen : volume U = 1)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) :
    let F := Pairing.total chargePlan (Low.price (tariff hq)) (fun y => verticalCost (I y))
    (∫ x, F (transverse U I x)) ≤ (∫ x, F (transverse U (firstRows I) x)) +
      ∫ y in U, fee (verticalCost (I y)) (volume.real (I y)) (height (1/6) (I y)) := by
  intro F
  have hu : volume U ≠ ⊤ := by simp [hlen]
  have h0 : F ∅ = 0 := by simp [F, Pairing.total, Pairing.bill, Pairing.curve]
  have hw := Pairing.finite_labels hu hI hf verticalCost
  refine pull_rows F (fun X => fee (verticalCost X) (volume.real X) (height (1/6) X))
    hU hu hI hs hf h0 ?_
  intro A B C X hA hB hC hab hd hsub hX hXR he
  have hle : volume.real (B ∪ C) ≤ 1 :=
    (measureReal_mono hsub hu).trans_eq (by simp [Measure.real, hlen])
  obtain ⟨hex, hv, hm, hmr, hmA, hvr⟩ := missing hX hXR
  rw [firstHeight, hex]
  exact total_pair hq hA hB hC hab hd (measure_ne_top_of_subset hsub hu) hle
    (hw.mono_set hsub) (fun y hy => congrArg verticalCost (he y hy)) hv hm hmr hmA hvr

end JointEntropy.Sept
