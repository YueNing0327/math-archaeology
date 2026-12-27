import JointEntropy.PentProjectionDonation

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

theorem column_grant (hx : 0 < x) (hf : ∀ y z, y ∈ I z ↔ z ∈ J y)
    (hT : 0 < T) (hr : Rates p opp (nlen x (deck I)) (nlen x (poor I)) T a c) (y : Fin m) :
    (∑ z, wid m x * grant opp x I (earlySet x T I J) a c y z) ≤
      ∑ z, wid m x * (if z ∈ J y then deposit opp x I J p y z else 0) := by
  let L := nlen x (deck I)
  let r := nlen x (J y)
  let b := nlen x (poor I)
  let l := liquid p opp L r
  let d := lift 1 r - lift 1 L
  have hsub := column_sub hf y
  have hle : r ≤ L := nlen_mono hx hsub
  have hw := wid_nn hx m
  by_cases hy : y ∈ earlySet x T I J
  · have h₀ : T ≤ r := le_trans hy (nlen_mono hx sdiff_subset)
    have hm : r ∈ Ioc (0:ℝ) L := ⟨hT.trans_le h₀,hle⟩
    have hb : nlen x (poor I \ J y) ≤ min b (L-r) := by
      refine le_min (nlen_mono hx sdiff_subset) ?_
      rw [← show nlen x (deck I \ J y) = L-r from nlen_diff hx hsub]
      exact nlen_mono hx (sdiff_subset_sdiff_left (poor_sub I))
    refine le_trans (b := nlen x (poor I \ J y)*a) ?_
      ((mul_le_mul_of_nonneg_right hb hr.early_nn).trans ((hr.early _ hm h₀).trans ?_))
    · rw [nlen_ind]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ hw
      by_cases hz : z ∈ poor I <;> by_cases h : z ∈ J y <;> simp [grant,hz,hy,hf,h]
      exact mul_le_of_le_one_left hr.early_nn (fraction_mem opp x z).2
    · rw [nlen_ind]
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ hw
      by_cases h : z ∈ J y
      · simp only [h,ite_true,deposit]
        apply add_le_add le_rfl
        cases opp
        · simp [fraction_full,r]
        simp only [ite_true]
        exact mul_nonneg (fraction_mem _ _ _).1 (sub_nonneg.mpr (lift_anti hm.1 hm.2))
      simp [h]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ hw
  by_cases h : z ∈ J y
  · have hm : r ∈ Ioc (0:ℝ) L := ⟨nlen_pos hx h,hle⟩
    have hl : 0 ≤ l := hr.liquid_nn _ hm
    have hd : 0 ≤ d := sub_nonneg.mpr (lift_anti hm.1 hm.2)
    have hh : c ≤ l + d := by
      have ht := hr.late _ hm (late_le hx hy)
      unfold l d L r; linarith only [ht]
    have hbase : fraction opp x z * c ≤ l + fraction opp x z * d := by
      rw [← sub_le_iff_le_add,← mul_sub]
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh) (fraction_mem _ _ _).1).trans
        (mul_le_of_le_one_left hl (fraction_mem _ _ _).2)
    by_cases hz : z ∈ poor I
    · simp [grant,hy,hf,h,hz]; exact hbase
    simp [grant,hz,h]
    exact add_nonneg hl (mul_nonneg (fraction_mem _ _ _).1 hd)
  simp [grant,hy,hf,h]

end JointEntropy.Grid.PentProjection
