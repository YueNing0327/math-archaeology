import JointEntropy.PentNormalGap
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site Ramp
variable {m : ℕ} {p L : ℝ}
private theorem by_cell (A : Set (Fin m)) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in strip A,f t) = ∑ x, A.indicator (fun j => ∫ t in segment j, f t) x := by
  have he : strip A = ⋃ j ∈ A.toFinset, segment j := by simp [strip]
  have hd : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint segment :=
    fun _ _ _ _ h => segment_disjoint h
  have hi (j : Fin m) : IntegrableOn f (segment j) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [he, integral_biUnion_finset _ (fun j _ => segment_measurable j) hd (fun j _ => hi j)]
  simpa using (Finset.sum_indicator_subset (fun j => ∫ t in segment j, f t)
    (Finset.subset_univ A.toFinset)).symm

private def rect (X Y : Set (Fin m)) : Rows m := fun y => if y ∈ X then Y else ∅

private theorem rect_shadow (X Y : Set (Fin m)) :
    shadow (rect X Y) = ∫ t in strip Y, len X t := by
  rw [shadow,by_cell Y (len_continuous X)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ Y
  · have he : col (rect X Y) x = X := by ext y; by_cases hy : y ∈ X <;> simp [col,rect,hy,h]
    rw [he,indicator_of_mem h]
  · have he : col (rect X Y) x = ∅ := by ext y; simp [col,rect,h]
    rw [he,indicator_of_notMem h];simp [len,cut,strip]

variable [NeZero m]
theorem rect_sum (X Y : Set (Fin m)) :
    (∫ t in strip Y, len X t)+(∫ t in strip X, len Y t) = frac X*frac Y := by
  have h : ∀ x y, x ∈ rect X Y y ↔ y ∈ rect Y X x := by
    intro x y;by_cases hx : x ∈ Y <;> by_cases hy : y ∈ X <;> simp [rect,hx,hy]
  rw [← rect_shadow,← rect_shadow,shadow_sum _ _ h,sheetArea,← mean_indicator]
  refine congrArg (fun z : ℝ => z/m) (Finset.sum_congr rfl fun y _ => ?_)
  by_cases hy : y ∈ X <;> simp [rect,hy,frac]

theorem len_integral (X : Set (Fin m)) :
    (∫ t in Ioo (0:ℝ) 1, len X t) + moment X = frac X := by
  have hf : frac (univ : Set (Fin m)) = 1 := by simp [frac,NeZero.ne m]
  have he := strip_lower (A := (univ : Set (Fin m))) (fun _ _ _ _ => mem_univ _)
  rw [hf] at he
  have ht : EqOn (len (univ : Set (Fin m))) (fun x => x) (strip X) := by
    intro x hx
    change volume.real (strip (univ : Set (Fin m)) ∩ Ioo 0 x) = x
    rw [measureReal_congr (he.inter (Filter.EventuallyEqSet.rfl : Ioo 0 x =ᵐ[volume] Ioo 0 x)),
      inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl (strip_sub X hx).2.le),
      Real.volume_real_Ioo_of_le (strip_sub X hx).1.le,sub_zero]
  have h := rect_sum X univ
  rw [setIntegral_congr_set he, setIntegral_congr_fun (strip_measurable X) ht,hf,mul_one] at h
  exact h

theorem sub_deck (I : Rows m) (x : Fin m) : col I x ⊆ deck I := by
  intro y hy
  change 0 < ((I y).ncard:ℝ)/m
  exact div_pos (Nat.cast_pos.mpr ((ncard_pos (I y).toFinite).mpr ⟨x,hy⟩))
    (Nat.cast_pos.mpr (NeZero.pos m))

theorem shadow_upper (I J : Rows m) (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    shadow I ≤ ∫ t in strip (deck J), len (deck I) t := by
  rw [shadow,by_cell (deck J) (len_continuous _)]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ deck J
  · rw [indicator_of_mem hx]
    refine setIntegral_mono_on ((len_continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((len_continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (segment_measurable x) ?_
    intro t _
    exact measureReal_mono (inter_subset_inter (sub_strip (sub_deck I x)) (Subset.refl _))
      (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  · have he : col I x = ∅ := by
      refine not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ => hx ?_
      exact sub_deck J y ((h x y).mp hy)
    rw [indicator_of_notMem hx,he];simp [len,cut,strip]

end JointEntropy.Grid.Pent
