import JointEntropy.PentNormalBudget
import JointEntropy.PentNormalMiddle
open scoped Classical
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
variable {m : ℕ}
theorem mean_indicator (S : Set (Fin m)) (d : ℝ) :
    (∑ y, S.indicator (fun _ => d) y) / (m:ℝ) = frac S*d := by
  have h : (∑ y, S.indicator (fun _ => d) y) = (S.ncard:ℝ)*d := by
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => d) (Finset.subset_univ S.toFinset)
  rw [h, frac]
  ring

theorem collect (I : Rows m) (f : Fin m → ℝ) {d e : ℝ} (he : 0 ≤ e)
    (hz : ∀ y, y ∉ deck I → f y ≤ 0)
    (hg : ∀ y, y ∈ deck I → y ∉ poor I → f y ≤ d)
    (hb : ∀ y, y ∈ deck I → y ∈ poor I → f y ≤ d+e) :
    (∑ y, f y) / (m:ℝ) ≤ frac (deck I)*d + frac (poor I)*e := by
  rw [← mean_indicator, ← mean_indicator, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
  by_cases hy : y ∈ deck I
  · rw [indicator_of_mem hy]
    by_cases hp : y ∈ poor I
    · rw [indicator_of_mem hp]
      exact hb y hy hp
    · rw [indicator_of_notMem hp, add_zero]
      exact hg y hy hp
  · rw [indicator_of_notMem hy, zero_add]
    exact (hz y hy).trans (indicator_nonneg (fun _ _ => he) _)


private theorem mid_bad (hp : 1 < p) (hu : p ≤ 9.5) (hv : v ∈ Icc (0:ℝ) 1)
    (hL : L ∈ Icc (4/9:ℝ) 1) (ht : L ≤ 3/4) :
    v*(1-D₃ L-slack L)+kernel p v ≤ (1-D₃ L-slack L)+8/9*D₃ L := by
  have hd := long_price hL
  have hs : slack L ≤ 0.1 := by unfold slack; split_ifs <;> linarith only [ht]
  have h0 := sub_nonneg.mpr hv.2
  rcases le_total (1-v) (8/9) with h|h
  · linarith only [kmax hp hu hv,mul_le_mul_of_nonneg_right hs h0,
      mul_le_mul_of_nonneg_right h hd.1,h0]
  have hw : (8/9:ℝ)^10 ≤ (1-v)^(9.5:ℝ) := by
    refine (pow_le_pow_left₀ (by norm_num) h 10).trans ?_
    have hh := rpow_le_rpow_of_exponent_ge' h0 (sub_le_self _ hv.1)
      (by norm_num : (0:ℝ) ≤ 9.5) (by norm_num : (9.5:ℝ) ≤ 10)
    norm_num at hh ⊢;exact hh
  have hk := kernel_mono hp hu hv
  unfold kernel at hk ⊢
  linarith only [hk,mul_le_mul_of_nonneg_right hw h0,mul_le_mul_of_nonneg_right hs h0,
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hd.2.1),h0,hd.2.1,hv.1]

variable [NeZero m]
theorem first_general (hp : 1 < p) (hu : p ≤ 9.5) (hR : RectTest 5 p) (I : Rows m)
    (hB : 3/4 < frac (deck I) → 0.24*frac (deck I) ≤ frac (poor I)) :
    let L := frac (deck I)
    (∑ y, (frac (I y)*(1-D₃ L-slack L)+premium p (I y))) / (m:ℝ) + slack L*L ≤
      L^2 + frac (poor I)^2 := by
  let L := frac (deck I)
  let f := fun y => frac (I y)*(1-D₃ L-slack L)+premium p (I y)
  change (∑ y, f y) / (m:ℝ) + slack L*L ≤ L^2 + frac (poor I)^2
  have hL : L ∈ Icc (0:ℝ) 1 := frac_mem _
  have hz (y : Fin m) (hy : y ∉ deck I) : f y ≤ 0 := by
    have hf := le_antisymm (not_lt.mp (show ¬ 0 < frac (I y) from hy)) (frac_mem (I y)).1
    have h := premium_le_kernel hp (I y)
    simpa [f, hf, kernel] using h
  by_cases h : L ≤ 4/9
  · have hc : slack L = 0 := ite_eq_left (show L ≤ 1/2 by linarith only [h])
    have hn {y : Fin m} (hy : y ∈ deck I) : 0 < L :=
      div_pos (Nat.cast_pos.mpr ((ncard_pos (deck I).toFinite).mpr ⟨y,hy⟩))
        (Nat.cast_pos.mpr (NeZero.pos m))
    have hsum : (∑ y, f y) / (m:ℝ) ≤ L*0 + frac (poor I)*(2*L) := by
      refine collect I f (mul_nonneg (by norm_num) hL.1) hz ?_ ?_
      · intro y hy hgood
        have hd := short_price (L := L) ⟨hn hy,h⟩
        unfold f
        rw [hc, sub_zero]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (frac_mem _).1 (sub_nonpos.mpr hd))
          (premium_free hp hgood)
      · intro y hy _
        have ht := (premium_le_kernel hp (I y)).trans
          (rect3 hR ⟨hy,(frac_mem _).2⟩ ⟨hn hy,hL.2⟩)
        unfold f
        rw [hc]
        linarith only [ht]
    rw [hc]
    linarith only [hsum, sq_nonneg (L-frac (poor I))]

  have hl : L ∈ Icc (4/9:ℝ) 1 := ⟨(not_le.mp h).le,hL.2⟩
  obtain ⟨hd,_,hs,_⟩ := long_price hl
  have hg (y : Fin m) (_hy : y ∈ deck I) (hgood : y ∉ poor I) : f y ≤ 1-D₃ L-slack L :=
    (add_le_of_nonpos_right (premium_free hp hgood)).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hs) (frac_mem _).2)
  rcases le_or_gt L (3/4) with ht|ht
  · have hsum := collect I f (mul_nonneg (by norm_num : (0:ℝ) ≤ 8/9) hd) hz hg
      (fun y _ _ => (add_le_add le_rfl (premium_le_kernel hp (I y))).trans
        (mid_bad hp hu (frac_mem _) hl ht))
    linarith only [hsum,budget_mid hl (frac (poor I))]
  · have hsum := collect I f (add_nonneg hd (by norm_num : (0:ℝ) ≤ 0.08)) hz hg (by
      intro y _ _
      have hm := (premium_le_kernel hp (I y)).trans (kmax hp hu (frac_mem _))
      have hs' : slack L = 0.18 := by unfold slack;split_ifs <;> linarith
      unfold f;rw [hs']
      linarith only [hm,mul_nonneg (frac_mem (I y)).1 hd,(frac_mem (I y)).1])
    have hb := (budget_long ⟨ht.le,hL.2⟩ (frac_mem (poor I)).1).2 (hB ht)
    linarith only [hsum,hb]

end JointEntropy.Grid.Pent
