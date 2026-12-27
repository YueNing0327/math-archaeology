import JointEntropy.PentNormalFirst
open scoped Classical
noncomputable section
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
variable {m : ℕ} [NeZero m]
def good (I : Rows m) : Rows m := fun y => if y ∈ poor I then ∅ else I y

omit [NeZero m] in
private theorem good_gap (I : Rows m) (x : Fin m) :
    frac (deck I)-frac (packed I x)-frac (poor I) ≤ frac (deck (good I))-frac (packed (good I) x) := by
  have hs : deck I ⊆ deck (good I) ∪ poor I := by
    intro y hy
    by_cases h : y ∈ poor I
    · exact Or.inr h
    · left;change 0 < frac (good I y);simp only [good,ite_eq_right h];exact hy
  have ht : packed (good I) x ⊆ packed I x := by
    intro y hy
    change x.val < (good I y).ncard at hy
    unfold good at hy;split at hy
    · simp at hy
    · exact hy
  have h1 : frac (deck I) ≤ frac (deck (good I))+frac (poor I) := by
    rw [frac,frac,frac,← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((ncard_le_ncard hs).trans (ncard_union_le _ _))) (Nat.cast_nonneg _)
  have h2 : frac (packed (good I) x) ≤ frac (packed I x) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard ht)) (Nat.cast_nonneg _)
  linarith only [h1,h2]

omit [NeZero m] in
private theorem good_col (hp : 1 < p) (hu : p ≤ 9.5) (I : Rows m)
    (hl : 3/4 < frac (deck I)) (hb : frac (poor I) ≤ 0.24*frac (deck I)) (x : Fin m) :
    let L := frac (deck I)
    let v := frac (packed I x)
    L*kernel p (v/L) + v*D₃ L ≤ pay D₃ (packed I x) +
      (frac (deck (good I))-frac (packed (good I) x))*(1-D₃ L) := by
  intro L v
  let w := frac (deck (good I))-frac (packed (good I) x)
  have hL : L ∈ Ioc (0:ℝ) 1 := ⟨by unfold L;linarith only [hl],(frac_mem _).2⟩
  have hw : 0 ≤ w := sub_nonneg.mpr (stack_le _ _)
  have hd : 0.65 ≤ 1-D₃ L := (long_price (L := L) ⟨by unfold L;linarith only [hl],hL.2⟩).2.2.2 hl
  have hpos := mul_nonneg hw (show 0 ≤ 1-D₃ L by linarith only [hd])
  change L*kernel p (v/L)+v*D₃ L ≤ v*D₃ v+w*(1-D₃ L)
  rcases (show 0 ≤ v from (frac_mem _).1).eq_or_lt with h|h
  · simpa [← h,kernel] using hpos
  have hq : v/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos h hL.1,(div_le_one hL.1).mpr (stack_le I x)⟩
  rcases le_total (2/3) (v/L) with ht|ht
  · have ht' := mul_le_mul_of_nonneg_left (no_excess hp hu hL ⟨ht,hq.2⟩) hL.1.le
    rw [← mul_assoc L (v/L),mul_div_cancel₀ _ hL.1.ne'] at ht'
    linarith only [ht',hpos]
  · have ht' := mul_le_mul_of_nonneg_left (angle3 hp hu hL hq) hL.1.le
    rw [mul_add,← mul_assoc L (v/L),mul_div_cancel₀ _ hL.1.ne',mul_left_comm L (slack L),
      mul_sub L,mul_one,mul_div_cancel₀ _ hL.1.ne'] at ht'
    have hs : slack L = 0.18 := by unfold slack L;split_ifs <;> linarith
    rw [hs] at ht'
    have hgap : L-v-frac (poor I) ≤ w := good_gap I x
    have hb' : frac (poor I) ≤ 0.24*L := hb
    linarith only [ht',hgap,hb',(div_le_iff₀ hL.1).mp ht,mul_le_mul_of_nonneg_left hd hw,hL.1]

theorem good_due (hp : 1 < p) (hu : p ≤ 9.5) (I : Rows m)
    (hl : 3/4 < frac (deck I)) (hb : frac (poor I) ≤ 0.24*frac (deck I)) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    let W := (∑ y, frac (good I y))/(m:ℝ)
    due p I+V*D₃ L ≤ (∑ x, pay D₃ (col I x))/(m:ℝ)+(frac (deck (good I))-W)*(1-D₃ L) := by
  intro L V W
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => good_col hp hu I hl hb x
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    Finset.sum_sub_distrib,stack_mass,stack_mass,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have h1 := div_le_div_of_nonneg_right (h.trans (add_le_add (stack I D₃ concave_three) le_rfl)) hm.le
  rw [add_div,add_div,mul_div_right_comm,mul_div_right_comm (_-_) _ (m:ℝ),
    sub_div,mul_div_cancel_left₀ _ hm.ne'] at h1
  rw [due_eq hp I];exact h1

theorem good_first (hp : 1 < p) (hu : p ≤ 9.5) (I : Rows m)
    (hl : 3/4 < frac (deck I)) :
    let L := frac (deck I)
    let V := (∑ y, frac (I y))/(m:ℝ)
    let W := (∑ y, frac (good I y))/(m:ℝ)
    V*(1-D₃ L)+(∑ y, premium p (I y))/(m:ℝ)+(frac (deck (good I))-W)*(1-D₃ L) ≤
      L^2 + frac (poor I)^2 := by
  intro L V W
  have hL : L ∈ Icc (4/9:ℝ) 1 := ⟨by unfold L;linarith only [hl],(frac_mem _).2⟩
  have hd := (long_price hL).1
  let f := fun y => frac (I y)*(1-D₃ L)+premium p (I y)+
    ((deck (good I)).indicator (fun _ => (1:ℝ)) y-frac (good I y))*(1-D₃ L)
  have hsum : (∑ y, f y)/(m:ℝ) ≤ L*(1-D₃ L)+frac (poor I)*D₃ L := by
    apply collect I f hd
    · intro y hy
      have hf := le_antisymm (not_lt.mp (show ¬ 0 < frac (I y) from hy)) (frac_mem (I y)).1
      have hg : frac (good I y) = 0 := by
        unfold good;split
        · simp [frac]
        · exact hf
      have hn : y ∉ deck (good I) := by change ¬ 0 < frac (good I y);simp [hg]
      simpa [f,hg,hf,hn,kernel] using premium_le_kernel hp (I y)
    · intro y hy hgood
      have hg : good I y = I y := ite_eq_right hgood
      have he : y ∈ deck (good I) := by change 0 < frac (good I y);rw [hg]; exact hy
      unfold f;rw [indicator_of_mem he,hg]
      linarith only [premium_free hp (X := I y) hgood]
    · intro y _ hpoor
      have hg : good I y = ∅ := ite_eq_left hpoor
      have hn : y ∉ deck (good I) := by change ¬ 0 < frac (good I y);simp [hg,frac]
      unfold f; rw [indicator_of_notMem hn,hg,show frac (∅ : Set (Fin m))=0 by simp [frac]]
      linarith only [(premium_le_kernel hp (I y)).trans (kmax hp hu (frac_mem _)),
        mul_nonneg (frac_mem (I y)).1 hd,(frac_mem (I y)).2]
  unfold f at hsum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    Finset.sum_sub_distrib,add_div,add_div,mul_div_right_comm,mul_div_right_comm (_-_) _ (m:ℝ),
    sub_div,mean_indicator,mul_one] at hsum
  exact hsum.trans (budget_long ⟨hl.le,hL.2⟩ (frac_mem (poor I)).1).1

end JointEntropy.Grid.Pent
