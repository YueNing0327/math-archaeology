import JointEntropy.PentPlaneGrant

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

def flat (opp : Bool) (x : ℝ) (I : Rows m) (y z : Fin m) :=
  core opp (nlen x (deck I)) (nlen x (I z)) (gapLen x I z) + log (rank (I z) y/frac (I z))

theorem split_point (hx : 0 < x) (hf : ∀ y z, y ∈ I z ↔ z ∈ J y)
    (y z : Fin m) (hy : y ∈ I z) (opp : Bool) (p : ℝ) :
    fraction opp x z * flat opp x I y z + deposit opp x I J p y z + insideAt p opp x I J y =
      fraction opp x z * dueAt x I J y z + bonus opp I J y z := by
  have h₁ : 0 < frac (J y) := by simpa [nlen] using nlen_pos zero_lt_one ((hf y z).mp hy)
  have h₂ : 0 < frac (deck I) := by
    simpa [nlen] using nlen_pos zero_lt_one (column_sub hf y ((hf y z).mp hy))
  have h₃ := h₂.trans_le (rank_ge (deck I) z)
  have he : Δ I J y z = log (rank (deck I) z / frac (deck I)) + H I J y := by
    rw [Δ,H,log_div h₃.ne' h₁.ne',log_div h₃.ne' h₂.ne',log_div h₂.ne' h₁.ne']; ring
  simp only [flat,core,gapLen,add_sub_cancel,dueAt,deposit,liquid,insideAt,bonus,he,H,lift_scale hx,
    nlen,div_div_div_cancel_right₀ hx.ne']
  cases opp <;> simp [fraction_full] <;> ring

omit [NeZero m] in
theorem basic_sum (opp : Bool) (x : ℝ) (I : Rows m) (z : Fin m) :
    fraction opp x z * basic opp x I z = ∑ y, wid m x *
      (if y ∈ I z then fraction opp x z * flat opp x I y z else 0) := by
  have aux : logIncome x (I z) = ∑ y, if y ∈ I z then wid m x * log (rank (I z) y/frac (I z)) else 0 := by
    rw [logIncome,← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [basic,nlen_ind,aux,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ I z <;> simp [h,flat]; ring

theorem floor_sum (hx : 0 < x) (I : Rows m) :
    x * (1/(m:ℝ)) * ∑ z, floor x I z = B (poor I) 1 := by
  rw [rank_formula]
  unfold floor
  rw [← Finset.sum_filter,show Finset.univ.filter (fun z => z ∈ poor I) = (poor I).toFinset by ext; simp,
    ← Finset.sum_div]
  field_simp

def receipts (opp : Bool) (x : ℝ) (I J : Rows m) :=
  ∑ y, ∑ z, if y ∈ I z then mask opp z x * dueAt x I J y z + 1/(m:ℝ) * bonus opp I J y z else 0

theorem sum_cash (hx : 0 < x) (hf : ∀ y z, y ∈ I z ↔ z ∈ J y) (p : ℝ) (opp : Bool) :
    x * ((∑ z, fraction opp x z * basic opp x I z) +
      (∑ y, ∑ z, wid m x * (if z ∈ J y then deposit opp x I J p y z else 0)) +
      ∑ y, nlen x (J y) * insideAt p opp x I J y) = receipts opp x I J := by
  simp_rw [basic_sum,nlen_ind]
  rw [Finset.sum_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hy : y ∈ I z
  · simp only [hy,(hf y z).mp hy,ite_true,← mul_add,wid,split_point hx hf y z hy]
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    unfold fraction
    field_simp
  simp [hy,mt (hf y z).mpr hy]

end JointEntropy.Grid.PentProjection
