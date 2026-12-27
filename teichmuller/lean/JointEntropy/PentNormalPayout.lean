import JointEntropy.PentNormalMoment
import JointEntropy.PentNormalReserve
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site
variable {m : ℕ} {p L : ℝ}
variable [NeZero m]
theorem row_exit (I : Rows m) (y : Fin m) :
    let L := frac (deck I)
    let B := frac (poor I)
    let J := deck (col I)
    let P := frac J
    let U := extra L J
    let f := frac (I y)
    L*(2*L*f+L*pay D₂ (I y)) + (deck I).indicator (fun _ => (L+B)*U) y ≤
      (deck I).indicator (fun _ => L*(L^2+(2-L)*P)) y + (poor I).indicator (fun _ => L*U+B*L^2) y := by
  intro L B J P U f
  have hl : L ∈ Icc (0:ℝ) 1 := frac_mem _
  have hb : 0 ≤ B := (frac_mem _).1
  have hU : 0 ≤ U := setIntegral_nonneg (strip_measurable J) (fun _ _ => le_max_right _ _)
  have h0 := add_nonneg (mul_nonneg hl.1 hU) (mul_nonneg hb (sq_nonneg L))
  by_cases hy : y ∈ deck I
  · rw [indicator_of_mem hy,indicator_of_mem hy]
    have hf : f ∈ Ioc (0:ℝ) 1 := ⟨hy,(frac_mem _).2⟩
    have hB : B ≤ L := by
      have hs : poor I ⊆ deck I := fun _ hx => MinAxis.bad_nonempty hx
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hs)) (Nat.cast_nonneg _)
    have hs : I y ⊆ J := fun x hx => sub_deck (col I) y hx
    have hfP : f ≤ P := div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hs)) (Nat.cast_nonneg _)
    have hT := reserve_bounds hl hf
    have ht := (sq_nonneg _).trans hT.1
    have he : L^2+(2-L)*P-(2*L*f+L*pay D₂ (I y)) = (2-L)*(P-f)+reserve L f := by
      unfold pay reserve f;ring
    by_cases h : y ∈ poor I
    · rw [indicator_of_mem h]
      have hu : U ≤ (1-L)*(P-f)+L^2+reserve L f := by
        have hh : U ≤ (1-L)*P := extra_upper hl.2 J
        linarith only [hh,hT.2]
      have hh : U-L^2 ≤ L^2+(2-L)*P-(2*L*f+L*pay D₂ (I y)) := by
        rw [he];linarith only [hu,hfP]
      have hr : 0 ≤ L^2+(2-L)*P-(2*L*f+L*pay D₂ (I y)) := by
        rw [he];exact add_nonneg (mul_nonneg (by linarith only [hl.2]) (sub_nonneg.mpr hfP)) ht
      linarith only [mul_le_mul_of_nonneg_left hh hb,mul_le_mul_of_nonneg_right hB hr]
    · rw [indicator_of_notMem h]
      have hu : U ≤ (1-L)*(P-f)+reserve L f/2 := by
        have hh := extra_diff hl.2 hs
        rw [extra_good hl.1 (X := I y) h] at hh
        exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hT.1 (by norm_num)))
      have hh : 2*U ≤ L^2+(2-L)*P-(2*L*f+L*pay D₂ (I y)) := by
        rw [he];linarith only [hu,mul_nonneg hl.1 (sub_nonneg.mpr hfP)]
      linarith only [mul_le_mul_of_nonneg_left hh hl.1,mul_le_mul_of_nonneg_right hB hU]
  · rw [indicator_of_notMem hy,indicator_of_notMem hy]
    have hf : f = 0 := le_antisymm (not_lt.mp hy) (frac_mem _).1
    have he : pay D₂ (I y) = 0 := by change f*D₂ f=0;rw [hf,zero_mul]
    rw [he,hf];simp only [mul_zero,add_zero,zero_add]
    exact indicator_nonneg (fun _ _ => h0) _

theorem exit_budget (I : Rows m) :
    let L := frac (deck I)
    let B := frac (poor I)
    let J := deck (col I)
    2*sheetArea I + (∑ y, pay D₂ (I y))/(m:ℝ) + extra L J ≤ L^2+B^2+(2-L)*frac J := by
  intro L B J
  rcases (show 0 ≤ L from (frac_mem _).1).eq_or_lt with h|h
  · have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hz : deck I = ∅ := by
      refine not_nonempty_iff_eq_empty.mp fun hh => h.not_lt ?_
      exact div_pos (Nat.cast_pos.mpr ((ncard_pos (deck I).toFinite).mpr hh)) hm
    have hz' (y : Fin m) : frac (I y) = 0 := by
      have hy : y ∉ deck I := by simp [hz]
      exact le_antisymm (not_lt.mp hy) (frac_mem _).1
    have hu := extra_upper (show L ≤ 1 by rw [← h];norm_num) J
    unfold sheetArea pay;simp only [hz',zero_mul,Finset.sum_const_zero,zero_div]
    linarith only [hu,sq_nonneg L,sq_nonneg B,(frac_mem J).1]
  · have hs := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
      (fun y _ => row_exit I y)) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,add_div,add_div,mean_indicator,mean_indicator,mean_indicator,
      mul_div_assoc,add_div,mul_div_assoc,mul_div_assoc] at hs
    apply le_of_mul_le_mul_left _ (pow_pos h 2)
    unfold L B J sheetArea
    linarith only [hs]

end JointEntropy.Grid.Pent
