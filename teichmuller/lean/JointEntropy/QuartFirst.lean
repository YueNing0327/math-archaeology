import JointEntropy.QuartPlaneDefs
import JointEntropy.QuartPrice
import JointEntropy.QuartFirstPremium

/-! Rank-chain §6.4, (18): average the premium of the actual rows.
Only rows having positive prefix defect draw on the second projection. -/
namespace JointEntropy.Grid.Quart
open Set Real Teichmuller
open scoped Classical

variable {m : ℕ} {p : ℝ}

private theorem mean_indicator (S : Set (Fin m)) (d : ℝ) :
    (∑ y, S.indicator (fun _ => d) y) / (m:ℝ) = frac S*d := by
  have h : (∑ y, S.indicator (fun _ => d) y) = (S.ncard:ℝ)*d := by
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => d) (Finset.subset_univ S.toFinset)
  rw [h, frac]
  ring

private theorem collect (I : Rows m) (f : Fin m → ℝ) {d e : ℝ} (he : 0 ≤ e)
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

private theorem long_deck {L : ℝ} (hL : L ∈ Ioc (1/2:ℝ) 1) :
    tol L ≤ 1-D₂ L ∧ 0 ≤ D₂ L ∧ D₂ L ≤ 2*(1-L) := by
  have hl : 0 < L := by linarith only [hL.1]
  rw [D₂, ite_eq_right hL.1.not_ge]
  refine ⟨?_, sub_nonneg.mpr ((one_le_div hl).mpr hL.2), ?_⟩
  · unfold tol
    split
    · linarith only [((div_le_iff₀ hl).mpr
        (show 1 ≤ 2*L by linarith only [hL.1]) : (1:ℝ)/L ≤ 2)]
    · rename_i h
      linarith only [((div_le_iff₀ hl).mpr
        (show 1 ≤ 1.25*L by linarith only [h]) : (1:ℝ)/L ≤ 1.25)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hl]
    linarith only [mul_nonneg (sub_nonneg.mpr hL.1.le) (sub_nonneg.mpr hL.2)]

variable [NeZero m]

private theorem premium_gap (hp : 1 < p) (hR : RectTest 4 p) (L : ℝ) (Y : Set (Fin m)) :
    premium p Y ≤ (1-tol L)*(1-frac Y) := by
  have hp₀ := zero_lt_one.trans hp
  have h₀ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp.le)
  have h₁ : tol L ≤ 1/p := by
    have h := (rect_iff (by norm_num) hp.le).mp hR
    apply le_trans _ (one_div_le_one_div_of_le hp₀ (h.trans four_upper.le))
    unfold tol
    split <;> norm_num
  have hy := sub_nonneg.mpr (frac_mem Y).2
  refine (premium_le_kernel hp Y).trans ?_
  unfold kernel
  exact (mul_le_of_le_one_right (mul_nonneg h₀ hy)
    (sub_le_self _ (rpow_nonneg hy p))).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h₁ 1) hy)

/-- The first transfer budget on a single plane, including the empty plane. -/
theorem first_pay (hp : 1 < p) (hR : RectTest 4 p) (I : Rows m) :
    let L := frac (deck I)
    (∑ y, (frac (I y)*(1-D₂ L-tol L)+premium p (I y))) / (m:ℝ) + tol L*L ≤
      L^2 + frac (poor I)^2 := by
  let L := frac (deck I)
  let f := fun y => frac (I y)*(1-D₂ L-tol L)+premium p (I y)
  change (∑ y, f y) / (m:ℝ) + tol L*L ≤ L^2 + frac (poor I)^2
  have hL : L ∈ Icc (0:ℝ) 1 := frac_mem _
  have hz (y : Fin m) (hy : y ∉ deck I) : f y ≤ 0 := by
    have hf := le_antisymm (not_lt.mp (show ¬ 0 < frac (I y) from hy)) (frac_mem (I y)).1
    have h := premium_le_kernel hp (I y)
    simpa [f, hf, kernel] using h
  by_cases h : L ≤ 1/2
  · have hc : tol L = 0 := ite_eq_left (show L ≤ 4/5 by linarith only [h])
    have hn {y : Fin m} (hy : y ∈ deck I) : 0 < L :=
      div_pos (Nat.cast_pos.mpr ((ncard_pos (deck I).toFinite).mpr ⟨y,hy⟩))
        (Nat.cast_pos.mpr (NeZero.pos m))
    have hsum : (∑ y, f y) / (m:ℝ) ≤ L*0 + frac (poor I)*(2*L) := by
      refine collect I f (mul_nonneg (by norm_num) hL.1) hz ?_ ?_
      · intro y hy hgood
        have hd : 1 ≤ D₂ L := by
          have ht : 2 ≤ √(2/L) := by
            rw [Real.le_sqrt' (by norm_num), le_div_iff₀ (hn hy)]
            linarith only [h]
          rw [D₂, ite_eq_left h]
          linarith only [ht]
        unfold f
        rw [hc, sub_zero]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (frac_mem _).1 (sub_nonpos.mpr hd))
          (premium_free hp hgood)
      · intro y hy _
        have ht := (premium_le_kernel hp (I y)).trans
          (rect_step hR ⟨hy,(frac_mem _).2⟩ ⟨hn hy,hL.2⟩)
        unfold f
        rw [hc]
        linarith only [ht]
    rw [hc]
    linarith only [hsum, sq_nonneg (L-frac (poor I))]
  · obtain ⟨hc, hd, he⟩ := long_deck (L := L) ⟨not_le.mp h,hL.2⟩
    have hsum : (∑ y, f y) / (m:ℝ) ≤ L*(1-D₂ L-tol L) + frac (poor I)*(2*(1-L)) := by
      refine collect I f (mul_nonneg (by norm_num) (sub_nonneg.mpr hL.2)) hz ?_ ?_
      · intro y _ hgood
        exact (add_le_of_nonpos_right (premium_free hp hgood)).trans
          (mul_le_of_le_one_left (sub_nonneg.mpr hc) (frac_mem _).2)
      · intro y _ _
        unfold f
        linarith only [premium_gap hp hR L (I y), mul_nonneg (frac_mem (I y)).1 hd, he]
    have inv : L*(1/L) = 1 := by
      have hL₀ : 0 < L := by linarith only [h]
      field_simp
    rw [D₂, ite_eq_right h] at hsum
    linarith only [hsum, inv, sq_nonneg (1-L-frac (poor I))]

end JointEntropy.Grid.Quart
