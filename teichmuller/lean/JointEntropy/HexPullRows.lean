import JointEntropy.HexPullSum
import JointEntropy.HexSmallDefs
import JointEntropy.HexMissing
import JointEntropy.HexSort
import JointEntropy.PairFinish

/-! six-small.md §2. Actual finite row classes are labelled by their
sets, not by grid points. At each source height the active column's
displacement is shared by its excess labels using their full fiber mass.
The good labels can be omitted only after proving equality a.e. -/

namespace JointEntropy.Hex
open MeasureTheory Set
open scoped Classical

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R p z b : ℝ}

theorem pull_charged_rows (F : Set ℝ → ℝ) (d : Set ℝ → ℝ)
    (hd : ∀ X, height 0.157 X = 0 → d X = 0) (hg : 0 ≤ g p z) (hb : 0 < b)
    (hU : MeasurableSet U) (hu : volume U ≠ ⊤)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (hwidth : Grid.Six.badWidth U I = b) (h0 : F ∅ = 0)
    (hstep : ∀ {A B C S X : Set ℝ}, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      MeasurableSet S → A ⊆ B → Disjoint B C → A ∪ C ⊆ S → volume.real (S \ A) ≤ b →
      S ⊆ U → B ∪ C ⊆ U → MeasurableSet X → X ⊆ Ioo 0 R → 0 < height 0.157 X →
      (∀ y ∈ C, I y = X) →
      volume.real (X \ Ioo 0 (firstHeightAt 0.157 X)) *
        (F (A ∪ C)-F A-g p z*(feeAt 0.157 S/b)*volume.real C) ≤
        volume.real (Ioo 0 (firstHeightAt 0.157 X) \ X)*(F (B ∪ C)-F B) + d X*volume.real C) :
    (∫ x, F (transverse U I x)) ≤ (∫ x, F (transverse U (firstRowsAt 0.157 I) x)) +
      (∫ y in U, d (I y)) + ∫ x, g p z * feeAt 0.157 (transverse U I x) := by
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
  have he' (x : ℝ) : pull (activeRows (firstRowsAt 0.157 J) x) = transverse U (firstRowsAt 0.157 I) x := by
    ext y
    exact and_congr_right fun _ => mem_activeRows
  let cell (j : range I) := pull {j}
  let bill (j : range I) := volume.real (cell j) * d (J j)
  have herr : (∑ j, bill j) = ∫ y in U, d (I y) := by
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
  have hlen (j : range I) : firstRowsAt 0.157 J j = Ioo 0 (volume.real (firstRowsAt 0.157 J j)) := by
    have hh := missing (hj j).1 (hj j).2
    have hp : 0 ≤ firstHeightAt 0.157 (J j) := hh.2.2.1.trans hh.2.2.2.1
    rw [firstRowsAt, Real.volume_real_Ioo_of_le hp, sub_zero]
  have hi (S : Finset (range I)) (i : range I) : pull (insert i S) = pull S ∪ cell i := by
    ext y
    simp only [cell, pull, mem_union, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    tauto
  let good := Finset.univ.filter (fun j : range I => height 0.157 (J j) = 0)
  let G := fun S => g p z * feeAt 0.157 (pull S)
  let share := fun S i => g p z * (feeAt 0.157 (pull S)/b) * volume.real (cell i)
  have hgood (i : range I) : i ∈ good ↔ height 0.157 (J i) = 0 := by simp [good]
  have hpos {i : range I} (hi : i ∉ good) : 0 < height 0.157 (J i) :=
    lt_of_le_of_ne (height_bounds (J i)).1 (Ne.symm (mt (hgood i).mpr hi))
  have hpaid (T : Finset (range I)) (ht : Disjoint T good) : volume.real (pull T) ≤ b := by
    rw [← hwidth, Grid.Six.badWidth, measureReal_restrict_apply' hU]
    refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_right hu)
    exact fun y hy => ⟨hpos (i := label y) (Finset.disjoint_left.mp ht hy.2), hy.1⟩
  have hbudget (S T : Finset (range I)) (ht : Disjoint (S \ T) good) :
      (∑ i ∈ S \ T, share S i) ≤ G S := by
    have hfee : 0 ≤ feeAt 0.157 (pull S) :=
      mul_nonneg (by positivity) (height_bounds (pull S)).1
    have hsum : (∑ i ∈ S \ T, volume.real (cell i)) = volume.real (pull (S \ T)) :=
      pull_sum (L := label) (S \ T) hu (fun i => hmeas {i})
    unfold share G
    rw [← Finset.mul_sum, hsum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hg
    exact (mul_le_mul_of_nonneg_left (hpaid _ ht) (div_nonneg hfee hb.le)).trans_eq
      (div_mul_cancel₀ _ hb.ne')
  have hg0 : G ∅ = 0 := by
    have hz : height 0.157 ∅ = 0 := le_antisymm (by simpa using (height_bounds ∅).2)
      (height_bounds ∅).1
    simp [G, pull, feeAt, hz]
  suffices h : (∫ x, F (pull (activeRows J x))) ≤
      (∫ x, F (pull (activeRows (firstRowsAt 0.157 J) x))) + (∑ j, bill j) +
      ∫ x, G (activeRows J x) by
    unfold G at h
    simp_rw [he, he', herr] at h
    exact h
  refine charged_sort (I := J) (J := firstRowsAt 0.157 J) (fun S => F (pull S))
    G bill share good hpull0 hg0 hbudget ?_ ?_ ?_
    (fun j => (hj j).1) (fun j => measure_ne_top_of_subset (hj j).2 measure_Ioo_lt_top.ne) hlen
  · intro A B S i hab hnot has hdis
    have hAB : pull A ⊆ pull B := fun _ hy => ⟨hy.1, hab hy.2⟩
    have hBC : Disjoint (pull B) (cell i) := by
      refine disjoint_left.mpr fun y hy hz => hnot ?_
      exact (Finset.mem_singleton.mp hz.2) ▸ hy.2
    have hsub : pull B ∪ cell i ⊆ U := union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)
    have hsame : ∀ y ∈ cell i, I y = J i :=
      fun _ hy => congrArg J (Finset.mem_singleton.mp hy.2)
    have hAS : pull A ∪ cell i ⊆ pull S := by
      rw [← hi A i]
      exact fun _ hy => ⟨hy.1, has hy.2⟩
    have hsA : volume.real (pull S \ pull A) ≤ b := by
      have heq : pull S \ pull A = pull (S \ A) := by
        ext y
        simp only [pull, mem_sdiff, mem_ofPred_eq, Finset.mem_sdiff]
        tauto
      rw [heq]
      exact hpaid _ hdis
    have hbad : i ∉ good := Finset.disjoint_left.mp hdis
      (Finset.mem_sdiff.mpr ⟨has (Finset.mem_insert_self _ _),fun h => hnot (hab h)⟩)
    rw [hi A i, hi B i, show bill i = d (J i) * volume.real (cell i) from mul_comm _ _]
    exact hstep (hmeas A) (hmeas B) (hmeas {i}) (hmeas S) hAB hBC hAS hsA
      (fun _ hy => hy.1) hsub (hj i).1 (hj i).2 (hpos hbad) hsame
  · intro i hg'
    exact ae_first_of_zero (hj i).1 (hj i).2 ((hgood i).mp hg')
  · intro i hg'
    simp only [bill, hd (J i) ((hgood i).mp hg'), mul_zero, le_refl]


end JointEntropy.Hex
