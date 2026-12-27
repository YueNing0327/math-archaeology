import JointEntropy.PentNormalThird
open scoped Classical
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
private theorem cancel_scaled {f : ℝ → ℝ} {c : ℝ}
    (hL : L ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc 0 L) (hc : 0 ≤ c)
    (h : L ∈ Ioc (0:ℝ) 1 → ∀ q ∈ Ioc (0:ℝ) 1,
      kernel p q - q*(f (L*q)-f L) ≤ c*(1-q)) :
    L*kernel p (v/L) + v*(f L+c) ≤ v*f v + c*L := by
  rcases hv.1.eq_or_lt with he|hv'
  · simp [← he, kernel, mul_nonneg hc hL.1]
  have hL' := hv'.trans_le hv.2
  have hq : v/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hv' hL', (div_le_one hL').mpr hv.2⟩
  have hu := mul_le_mul_of_nonneg_left (h ⟨hL',hL.2⟩ _ hq) hL.1
  rw [mul_sub, ← mul_assoc L (v/L), mul_div_cancel₀ _ hL'.ne',
    mul_left_comm L c, mul_sub L, mul_one, mul_div_cancel₀ _ hL'.ne'] at hu
  linarith only [hu]


variable {m : ℕ} [NeZero m]
theorem step3_pay (I : Rows m) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    (∑ y, pay D₃ (I y))/(m:ℝ) ≤ L^2 + V*(D₂ L-1) := by
  intro L V
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hi (y : Fin m) : pay D₃ (I y) ≤
      (deck I).indicator (fun _ => L) y + frac (I y)*(D₂ L-1) := by
    by_cases hy : y ∈ deck I
    · have hL : 0 < L := div_pos
        (Nat.cast_pos.mpr ((ncard_pos (deck I).toFinite).mpr ⟨y,hy⟩)) hm
      rw [indicator_of_mem hy]
      exact step3 ⟨hy,(frac_mem _).2⟩ ⟨hL,(frac_mem _).2⟩
    · have hz : frac (I y) = 0 := le_antisymm (not_lt.mp hy) (frac_mem _).1
      simp [pay, hz, hy]
  have hdeck : (∑ y, (deck I).indicator (fun _ => L) y) = ((deck I).ncard:ℝ)*L := by
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => L) (Finset.subset_univ (deck I).toFinset)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hi y)) hm.le).trans_eq ?_
  rw [Finset.sum_add_distrib, hdeck, ← Finset.sum_mul, add_div, mul_div_right_comm,
    mul_div_right_comm _ (D₂ L-1), sq]
  rfl


theorem middle_pay (hp : 1 < p) (hu : p ≤ 9.5) (I : Rows m) :
    let V := (∑ y, frac (I y))/(m:ℝ)
    ((∑ y, pay D₃ (I y))/(m:ℝ) ≤ cost p I - V + (∑ x, pay D₂ (col I x))/(m:ℝ)) ∧
    ((∑ y, pay D₂ (I y))/(m:ℝ) ≤ cost p I - V + (∑ x, pay D₁ (col I x))/(m:ℝ)) := by
  dsimp only [Quart.cost]
  constructor
  · have hc := due_pay hp I D₂ 0 concave_two (fun _ hv =>
      cancel_scaled (frac_mem _) hv le_rfl fun hl _ hq => by
        rw [zero_mul,sub_nonpos]; exact angle2 hp hu hl hq)
    have h := step3_pay I
    dsimp only at h hc
    linarith only [hc,h,sq_nonneg (frac (poor I))]
  · have hc := due_pay hp I D₁ 0 concave_one (fun _ hv => cancel_one hp (frac_mem _) hv)
    have h := step_pay I
    dsimp only at h hc
    linarith only [hc,h,sq_nonneg (frac (poor I))]


theorem third_due (hp : 1 < p) (hu : p ≤ 9.5) (I : Rows m) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    due p I + V*(D₃ L+slack L) ≤ (∑ x, pay D₃ (col I x))/(m:ℝ) + slack L*L := by
  exact due_pay hp I D₃ _ concave_three (fun _ hv =>
    cancel_scaled (frac_mem _) hv (slack_nonneg _) fun hl _ hq => by
      linarith only [angle3 hp hu hl hq])

end JointEntropy.Grid.Pent
