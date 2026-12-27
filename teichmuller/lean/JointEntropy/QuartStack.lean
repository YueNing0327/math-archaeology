import JointEntropy.QuartPlaneDefs

/-! Finite column majorization by stacking the rows, with no regularity
requirements on the entries of the incidence matrix. -/

noncomputable section
open Set
open scoped Classical
namespace JointEntropy.Grid.Quart

variable {m : ℕ}

private theorem inward {g : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) g)
    {x y u v : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hu : x ≤ u) (hv : x ≤ v) (hs : u + v = x + y) :
    g x + g y ≤ g u + g v := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := Icc_subset_segment
    (show u ∈ Icc x y from ⟨hu, by linarith only [hv, hs]⟩)
  simp only [smul_eq_mul] at he
  have he' : b*x + a*y = v := by linarith only [he, hs, congrArg (· * (x+y)) hab]
  have h₁ := hf.2 hx hy ha hb hab
  have h₂ := hf.2 hx hy hb ha (by linarith only [hab])
  simp only [smul_eq_mul, he, he'] at h₁ h₂
  linarith only [h₁, h₂, congrArg (· * (g x + g y)) hab]

private theorem frac_sub {T S : Set (Fin m)} (ht : T ⊆ S) : frac T ≤ frac S :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard ht)) (Nat.cast_nonneg _)

private theorem increment {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) (fun x => x*f x))
    {T S : Set (Fin m)} {i : Fin m} (ht : T ⊆ S) (hi : i ∉ S) :
    pay f (insert i S) - pay f S ≤ pay f (insert i T) - pay f T := by
  have hs : frac S + frac (insert i T) = frac T + frac (insert i S) := by
    unfold frac
    rw [ncard_insert_of_notMem (show i ∉ T from fun he => hi (ht he)),
      ncard_insert_of_notMem hi, Nat.cast_add, Nat.cast_add]
    ring
  have h := inward hf (frac_mem T) (frac_mem (insert i S)) (frac_sub ht)
    (frac_sub (subset_insert i T)) hs
  unfold pay
  linarith only [h]

private theorem sum_cost (A : Set (Fin m)) (d : ℝ) :
    (∑ x, A.indicator (fun _ => d) x) = (A.ncard:ℝ)*d := by
  simpa [ncard_eq_toFinset_card'] using
    Finset.sum_indicator_subset (fun _ => d) (Finset.subset_univ A.toFinset)

/-- Insert a shortest row last. Every column it hits in the packed
matrix already contains all the other rows, minimizing its increment. -/
private theorem stack_on (I : Rows m) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Icc 0 1) (fun x => x*f x)) (U : Finset (Fin m)) :
    (∑ x, pay f ((U : Set (Fin m)) ∩ packed I x)) ≤
      ∑ x, pay f ((U : Set (Fin m)) ∩ col I x) := by
  induction U using Finset.induction_on_min_value (fun i => (I i).ncard) with
  | empty => simp
  | insert i U hi hmin ih =>
    let T := (U : Set (Fin m))
    let inc := pay f (insert i T) - pay f T
    have hi' : i ∉ T := hi
    have hp (x : Fin m) :
        pay f (insert i T ∩ packed I x) - pay f (T ∩ packed I x) =
          (front (I i)).indicator (fun _ => inc) x := by
      by_cases hx : x ∈ front (I i)
      · have hm : i ∈ packed I x := hx
        have hsub : T ⊆ packed I x := fun j hj =>
          lt_of_lt_of_le (show x.val < (I i).ncard from hx) (hmin j hj)
        rw [insert_inter_of_mem hm, inter_eq_self_of_subset_left hsub, indicator_of_mem hx]
      · rw [insert_inter_of_notMem (show i ∉ packed I x from hx), sub_self, indicator_of_notMem hx]
    have ho (x : Fin m) :
        (I i).indicator (fun _ => inc) x ≤
          pay f (insert i T ∩ col I x) - pay f (T ∩ col I x) := by
      by_cases hx : x ∈ I i
      · rw [indicator_of_mem hx, insert_inter_of_mem (show i ∈ col I x from hx)]
        exact increment hf inter_subset_left hi'
      · rw [indicator_of_notMem hx, insert_inter_of_notMem (show i ∉ col I x from hx), sub_self]
    have hinc :
        (∑ x, (pay f (insert i T ∩ packed I x) - pay f (T ∩ packed I x))) ≤
          ∑ x, (pay f (insert i T ∩ col I x) - pay f (T ∩ col I x)) := by
      simp_rw [hp]
      rw [sum_cost, front_card, ← sum_cost]
      exact Finset.sum_le_sum fun x _ => ho x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hinc
    rw [Finset.coe_insert]
    unfold T at hinc
    linarith only [ih, hinc]

theorem stack {m : ℕ} [NeZero m] (I : Rows m) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Icc 0 1) (fun x => x*f x)) :
    (∑ x, pay f (packed I x)) ≤ ∑ x, pay f (col I x) := by
  simpa only [Finset.coe_univ, univ_inter] using stack_on I f hf Finset.univ

end JointEntropy.Grid.Quart
