import JointEntropy.HexRoofDefs

/-! six-height-dual.md §3. The two weighted occupancies come from
complementary pieces of the same column. The middle range uses the
concavity comparison on both the column and its complement. -/

open MeasureTheory Set
namespace JointEntropy.Hex

/-- Multiply the paired cost by the common mass. The two thresholds are
0.116/0.616 and 0.5/0.616. In the mixed cases the product of the
deviations gives the bound 0.058/0.616 < 0.095. -/
private theorem middle_cost {A B M W : ℝ}
    (ha : A ∈ Icc (0:ℝ) M) (hb : B ∈ Icc (0:ℝ) M)
    (hfront : min A (M-B)/2 ≤ W) (hback : 0.116*min B (M-A) ≤ W)
    (hh : 0.095*M ≤ W) :
    A*(M-B)/2 + 0.116*B*(M-A) ≤ W*M := by
  have hM := ha.1.trans ha.2
  have hb' := mul_le_mul_of_nonneg_right hback hM
  have hf' := mul_le_mul_of_nonneg_right hfront hM
  have hh' := mul_le_mul_of_nonneg_right hh hM
  rcases le_total (0.116*M) (0.616*A) with hA | hA <;>
    rcases le_total (0.616*B) (0.5*M) with hB | hB
  · rcases le_total A (M-B) with h | h
    · rw [min_eq_left h] at hf'
      linarith only [hf', mul_nonneg hb.1 (sub_nonneg.mpr hA)]
    · rw [min_eq_right h] at hf'
      linarith only [hf', mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hB)]
  · linarith only [hh', sq_nonneg M, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · linarith only [hh', sq_nonneg M, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · rcases le_total B (M-A) with h | h
    · rw [min_eq_left h] at hb'
      linarith only [hb', mul_nonneg ha.1 (sub_nonneg.mpr hB)]
    · rw [min_eq_right h] at hb'
      linarith only [hb', mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hA)]

private theorem paired_cost {A B M W ρ : ℝ} (hρ : ρ ∈ Icc (0:ℝ) 0.116)
    (ha : A ∈ Icc (0:ℝ) M) (hb : B ∈ Icc (0:ℝ) M)
    (hpay : A/2 + 0.116*B ≤ W ∨ (M-B)/2 + 0.116*(M-A) ≤ W ∨
      (min A (M-B)/2 ≤ W ∧ 0.116*min B (M-A) ≤ W ∧ 0.095*M ≤ W)) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ W := by
  rcases (ha.1.trans ha.2).eq_or_lt with hM | hM
  · have hA := le_antisymm (ha.2.trans hM.ge) ha.1
    have hB := le_antisymm (hb.2.trans hM.ge) hb.1
    simpa [hA, hB, ← hM] using hpay
  apply (mul_le_mul_iff_left₀ hM).mp
  rw [show ((1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M))*M =
    A*(M-B)/2 + ρ*B*(M-A) by field_simp]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hρ.2 hb.1) (sub_nonneg.mpr ha.2))) ?_
  rcases hpay with h | h | ⟨hf,hb',hh⟩
  · linarith only [mul_le_mul_of_nonneg_right h hM.le, mul_nonneg ha.1 hb.1]
  · linarith only [mul_le_mul_of_nonneg_right h hM.le,
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
  · exact middle_cost ha hb hf hb' hh

variable {Y : Type*} [MeasurableSpace Y]
  {K : ℝ → ℝ} {a m : ℝ}
  {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y} {ρ : ℝ}

/-- No atomlessness or strictly positive total variation is needed. -/
theorem set_cost (hK : Domination K a m) (hρ : ρ ∈ Icc (0:ℝ) 0.116)
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ ν.real S + K (ν.real S))
    (hD : MeasurableSet D) (heq : α.real univ = β.real univ)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    let A := α.real S
    let B := β.real S
    let M := α.real univ
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ reward a m (ν.real S) := by
  have hprob (T : Set Y) : ν.real T ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsplit (T : Set Y) : ν.real (T ∩ D) + ν.real (T ∩ Dᶜ) = ν.real T :=
    measureReal_inter_add_sdiff hD (measure_ne_top _ _)
  have hA (T : Set Y) (hT : MeasurableSet T) : α.real T ≤ K (ν.real (T ∩ D)) := by
    rw [haD T hT]
    linarith only [hξ _ (hT.inter hD)]
  have hB (T : Set Y) (hT : MeasurableSet T) : β.real T ≤ K (ν.real (T ∩ Dᶜ)ᶜ) := by
    have hm := hT.inter hD.compl
    have h := hξ _ hm.compl
    rw [hbD T hT, probReal_compl_eq_one_sub hm]
    rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm] at h
    linarith only [h]
  have hmin (T : Set Y) (hT : MeasurableSet T) :
      min (α.real T) (β.real Tᶜ) ≤ K (ν.real T) := by
    have hsub : T ⊆ (Tᶜ ∩ Dᶜ)ᶜ := fun _ ht h => h.1 ht
    exact (min_le_min (hA T hT) (hB Tᶜ hT.compl)).trans
      (hK.conc.min_le_of_mem_Icc (hprob _) (hprob _)
        ⟨measureReal_mono inter_subset_left, measureReal_mono hsub⟩)
  refine paired_cost hρ ⟨measureReal_nonneg, measureReal_mono (subset_univ S)⟩
    ⟨measureReal_nonneg, (measureReal_mono (μ := β) (subset_univ S)).trans_eq heq.symm⟩ ?_
  rcases le_total (ν.real S) 0.08 with h | h
  · left
    have ht : ν.real (S ∩ D) ∈ Icc (0:ℝ) (ν.real S) :=
      ⟨measureReal_nonneg, measureReal_mono inter_subset_left⟩
    refine le_trans ?_ (hK.small _ ⟨measureReal_nonneg,h⟩ _ ht)
    rw [hbD S hS]
    linarith only [hA S hS, hsplit S, measureReal_nonneg (μ := ξ) (s := S ∩ Dᶜ)]
  right
  rcases le_total 0.90 (ν.real S) with h' | h'
  · left
    have ht : ν.real (Sᶜ ∩ Dᶜ) ∈ Icc (0:ℝ) (1-ν.real S) :=
      ⟨measureReal_nonneg, (measureReal_mono inter_subset_left).trans_eq
        (probReal_compl_eq_one_sub hS)⟩
    have h₁ := hA Sᶜ hS.compl
    have h₂ := hB Sᶜ hS.compl
    rw [measureReal_compl hS] at h₁
    rw [measureReal_compl hS, ← heq, probReal_compl_eq_one_sub (hS.compl.inter hD.compl)] at h₂
    have hs := hsplit Sᶜ
    rw [probReal_compl_eq_one_sub hS] at hs
    rw [show ν.real (Sᶜ ∩ D) = 1-ν.real S-ν.real (Sᶜ ∩ Dᶜ) by linarith only [hs]] at h₁
    refine le_trans ?_ (hK.large _ ⟨h', (hprob S).2⟩ _ ht)
    linarith only [h₁,h₂]
  right
  obtain ⟨hu,hv,hm⟩ := hK.middle _ ⟨h,h'⟩
  have hf := hmin S hS
  have hb := hmin Sᶜ hS.compl
  rw [measureReal_compl hS, ← heq] at hf
  rw [compl_compl, measureReal_compl hS, min_comm, probReal_compl_eq_one_sub hS] at hb
  refine ⟨(div_le_div_of_nonneg_right hf (by norm_num)).trans hu,
    (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hv, ?_⟩
  exact (mul_le_mul_of_nonneg_left (hA _ MeasurableSet.univ) (by norm_num)).trans
    (hm _ (hprob _))

end JointEntropy.Hex

