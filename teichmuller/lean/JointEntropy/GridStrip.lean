import JointEntropy.GridDefs

/-! The genuine open intervals of the equal grid. Adjacent cells share
no points. An upper strip omits grid endpoints, so it agrees with its
terminal interval only up to a null set. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {m : ℕ}

theorem segment_measurable (i : Fin m) : MeasurableSet (segment i) :=
  measurableSet_Ioo

theorem segment_sub (i : Fin m) : segment i ⊆ Ioo (0:ℝ) 1 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  exact Ioo_subset_Ioo (by positivity) ((div_le_one hm).mpr hi)

theorem segment_length (i : Fin m) : volume.real (segment i) = 1/(m:ℝ) := by
  rw [segment, Real.volume_real_Ioo, ← sub_div, add_sub_cancel_left]
  exact max_eq_left (by positivity)

theorem segment_disjoint {i j : Fin m} (h : i ≠ j) : Disjoint (segment i) (segment j) := by
  have hsep {i j : Fin m} (hij : i < j) : Disjoint (segment i) (segment j) := by
    have hs : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Fin.lt_def.mp hij
    have hle := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) m)
    exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le hle).not_ge hy.1.le
  rcases lt_or_gt_of_ne h with hij | hji
  · exact hsep hij
  · exact (hsep hji).symm

theorem mem_strip {x : ℝ} {A : Set (Fin m)} :
    x ∈ strip A ↔ ∃ i ∈ A, x ∈ segment i := by simp [strip]

theorem strip_measurable (A : Set (Fin m)) : MeasurableSet (strip A) :=
  MeasurableSet.biUnion (Set.to_countable _) fun i _ => segment_measurable i

theorem strip_sub (A : Set (Fin m)) : strip A ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_strip.mp hx
  exact segment_sub i hi

theorem strip_insert (i : Fin m) (A : Set (Fin m)) :
    strip (insert i A) = segment i ∪ strip A := by
  ext x
  simp only [mem_strip, mem_insert_iff, mem_union]
  grind

theorem strip_union (A B : Set (Fin m)) : strip (A ∪ B) = strip A ∪ strip B := by
  ext x
  simp only [mem_strip, mem_union]
  grind

theorem strip_inter (A B : Set (Fin m)) : strip (A ∩ B) = strip A ∩ strip B := by
  ext x
  simp only [mem_strip, mem_inter_iff]
  constructor
  · rintro ⟨i, ⟨hi,hj⟩, hx⟩
    exact ⟨⟨i,hi,hx⟩, ⟨i,hj,hx⟩⟩
  · rintro ⟨⟨i,hi,xi⟩, ⟨j,hj,xj⟩⟩
    have he : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (segment_disjoint h) xi xj
    exact ⟨i, ⟨hi, he.symm ▸ hj⟩, xi⟩

theorem strip_volume (A : Set (Fin m)) : volume.real (strip A) = frac A := by
  let F := A.toFinite.toFinset
  have he : strip A = ⋃ i ∈ F, segment i := by
    simp [strip, F]
  have hd : (↑F : Set (Fin m)).PairwiseDisjoint segment :=
    fun _ _ _ _ h => segment_disjoint h
  rw [he, measureReal_biUnion_finset hd (fun i _ => segment_measurable i)
    (fun _ _ => measure_Ioo_lt_top.ne)]
  simp_rw [segment_length, Finset.sum_const, nsmul_eq_mul]
  rw [frac, Set.ncard_eq_toFinset_card A]
  unfold F
  ring

theorem frac_mem (A : Set (Fin m)) : frac A ∈ Icc (0:ℝ) 1 := by
  rw [← strip_volume]
  exact ⟨measureReal_nonneg, (measureReal_mono (strip_sub A) measure_Ioo_lt_top.ne).trans
    (by norm_num [Real.volume_real_Ioo])⟩

theorem strip_upper {A : Set (Fin m)} [NeZero m] (h : IsUpperSet A) :
    strip A =ᵐ[volume] Ioo (1-frac A) 1 := by
  have hsub : strip A ⊆ Ioo (1-frac A) 1 := by
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_strip.mp hx
    have hinc : Finset.Ici i ⊆ A.toFinite.toFinset := by
      intro j hj
      simpa only [Set.Finite.mem_toFinset] using h (Finset.mem_Ici.mp hj) hi
    have hcard : m - i.val ≤ A.ncard := by
      rw [← Fin.card_Ici, Set.ncard_eq_toFinset_card A]
      exact Finset.card_le_card hinc
    have hsum : (m:ℝ) ≤ (i.val:ℝ) + A.ncard := by
      exact_mod_cast (show m ≤ i.val + A.ncard by omega)
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hl : 1 - frac A ≤ (i.val:ℝ) / m := by
      rw [frac, sub_le_iff_le_add, ← add_div, one_le_div hm]
      exact hsum
    exact ⟨hl.trans_lt hi'.1, (strip_sub A hx).2⟩
  refine ae_eq_of_subset_of_measure_ge hsub ?_
    (strip_measurable A).nullMeasurableSet measure_Ioo_lt_top.ne
  have hs := measure_ne_top_of_subset hsub (measure_Ioo_lt_top (μ := volume)).ne
  apply le_of_eq
  apply (measureReal_eq_measureReal_iff measure_Ioo_lt_top.ne hs).mp
  rw [strip_volume, Real.volume_real_Ioo, sub_sub_cancel, max_eq_left (frac_mem A).1]

end JointEntropy.Grid

