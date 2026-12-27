import JointEntropy.PentProjectionFloor

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open scoped Classical
variable {I J : Rows m} {T a c : ℝ} {opp : Bool}

def earlySet (x T : ℝ) (I J : Rows m) := {y | T ≤ nlen x (J y \ poor I)}
def deposit (opp : Bool) (x : ℝ) (I J : Rows m) (p : ℝ) (y z : Fin m) :=
  liquid p opp (nlen x (deck I)) (nlen x (J y)) + fraction opp x z *
    (lift 1 (nlen x (J y)) - lift 1 (nlen x (deck I)))
def grant (opp : Bool) (x : ℝ) (I : Rows m) (E : Set (Fin m)) (a c : ℝ) (y z : Fin m) : ℝ :=
  if z ∈ poor I then fraction opp x z *
    ((if y ∈ E \ I z then a else 0) + (if y ∈ I z \ E then c else 0)) else 0

theorem early_lower (hx : 0 < x) (hf : ∀ y z, y ∈ I z ↔ z ∈ J y) : IsLowerSet (earlySet x T I J) := by
  intro y r hry hy
  refine le_trans hy (nlen_mono hx ?_)
  rintro z ⟨hz,hgood⟩
  exact ⟨(hf r z).mp (good_lower hgood hry ((hf y z).mpr hz)),hgood⟩

theorem nlen_ind (x : ℝ) (D : Set (Fin m)) (c : ℝ) :
    nlen x D * c = ∑ z, wid m x * (if z ∈ D then c else 0) := by
  rw [nlen_sum,Finset.sum_mul]
  simp only [mul_ite,mul_zero]
  simpa only [Set.coe_toFinset,Set.indicator_apply] using
    (Finset.sum_indicator_subset (fun _ => wid m x * c) (Finset.subset_univ D.toFinset)).symm

theorem column_sub (hf : ∀ y z, y ∈ I z ↔ z ∈ J y) (y : Fin m) : J y ⊆ deck I := by
  intro z hz
  have hy := (hf y z).mpr hz
  simpa [nlen,deck] using nlen_pos (x := 1) zero_lt_one hy

theorem nlen_diff (_hx : 0 < x) {A B : Set (Fin m)} (hs : A ⊆ B) :
    nlen x (B \ A) = nlen x B - nlen x A := by
  rw [nlen,nlen,nlen,frac,frac,frac,ncard_sdiff hs,Nat.cast_sub (ncard_le_ncard hs),sub_div,sub_div]

theorem wid_nn (hx : 0 < x) (m : ℕ) : 0 ≤ wid m x := by unfold wid; positivity

theorem grant_row (opp : Bool) (x : ℝ) (I : Rows m) (E : Set (Fin m)) (a c : ℝ) (z : Fin m) :
    (∑ y, wid m x * grant opp x I E a c y z) = fraction opp x z * relief x E a c I z := by
  by_cases h : z ∈ poor I
  · simp only [grant,relief,ite_eq_left h,mul_comm a (nlen _ _),mul_comm c (nlen _ _),nlen_ind,
      Finset.mul_sum,← Finset.sum_add_distrib,mul_add]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  · simp [grant,relief,h]

theorem late_le (hx : 0 < x) {y : Fin m} (hy : y ∉ earlySet x T I J) :
    nlen x (J y) ≤ nlen x (poor I) + T := by
  have hsub : J y ⊆ poor I ∪ (J y \ poor I) := by intro z hz; simp; tauto
  have h₁ := (ncard_le_ncard hsub).trans (ncard_union_le _ _)
  have h₂ : ((J y).ncard:ℝ) ≤ (poor I).ncard + (J y \ poor I).ncard := by exact_mod_cast h₁
  have h₃ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg m : (0:ℝ) ≤ m)) hx.le
  rw [add_div,add_div] at h₃
  exact h₃.trans (add_le_add le_rfl (le_of_not_ge hy))

end JointEntropy.Grid.PentProjection
