import JointEntropy.KernelDefs

/-! From initial boxes to arbitrary nonnegative decreasing tensor weights.
Extend each factor by zero at the right boundary. Its backward telescope
is a positive combination of indicators of inclusive prefixes. -/

noncomputable section
open Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {E : Set (Cell d m)} {f g : Cell d m → ℝ}

private theorem weightSum_add (E : Set (Cell d m)) (f g : Cell d m → ℝ) :
    weightSum (fun x => f x + g x) E = weightSum f E + weightSum g E := by
  rw [weightSum, indicator_add, Finset.sum_add_distrib]
  rfl

private theorem weightSum_scale (E : Set (Cell d m)) (c : ℝ) (f : Cell d m → ℝ) :
    weightSum (fun x => c*f x) E = c*weightSum f E := by
  simp only [weightSum, indicator_const_mul, Finset.mul_sum]

theorem BoxComparison.add (hf : BoxComparison E f) (hg : BoxComparison E g) :
    BoxComparison E (fun x => f x + g x) := by
  have h : boxMean E (fun x => f x + g x) = fun x => boxMean E f x + boxMean E g x := by
    funext x
    rw [boxMean, weightSum_add, mul_add]
    rfl
  rw [BoxComparison, h, weightSum_add, weightSum_add]
  exact add_le_add hf hg

theorem BoxComparison.smul (hf : BoxComparison E f) {c : ℝ} (hc : 0 ≤ c) :
    BoxComparison E (fun x => c*f x) := by
  have h : boxMean E (fun x => c*f x) = fun x => c*boxMean E f x := by
    funext x
    rw [boxMean, weightSum_scale, mul_left_comm]
    rfl
  rw [BoxComparison, h, weightSum_scale, weightSum_scale]
  exact mul_le_mul_of_nonneg_left hf hc

theorem BoxComparison.sum {ι : Type*} (S : Finset ι) (F : ι → Cell d m → ℝ)
    (h : ∀ i ∈ S, BoxComparison E (F i)) :
    BoxComparison E (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : boxMean E (fun _ => 0) = (fun _ => 0) := by
      funext x
      simp [boxMean, weightSum]
    simp only [Finset.sum_empty, BoxComparison, hz, le_refl]
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private def padded (w : Fin m → ℝ) (n : ℕ) : ℝ :=
  if h : n < m then w ⟨n,h⟩ else 0

private def dropAt (w : Fin m → ℝ) (n : ℕ) : ℝ := padded w n - padded w (n+1)

private theorem dropAt_nonneg {w : Fin m → ℝ} (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (n : ℕ) : 0 ≤ dropAt w n := by
  unfold dropAt padded
  by_cases h : n+1 < m
  · rw [dite_eq_left (by omega : n < m), dite_eq_left h]
    exact sub_nonneg.mpr (hw (by exact Nat.le_succ n))
  · rw [dite_eq_right h, sub_zero]
    split
    · exact hn _
    · exact le_rfl

private def initial (m n : ℕ) : Set (Fin m) := {x | x.val ≤ n}

private theorem initial_lower (m n : ℕ) : IsLowerSet (initial m n) :=
  fun i j h hj => Nat.le_trans (show j.val ≤ i.val from h) hj

private theorem prefix_decomposition (w : Fin m → ℝ) (x : Fin m) :
    w x = ∑ n ∈ Finset.range m, dropAt w n * (initial m n).indicator (fun _ => 1) x := by
  have hsub : Finset.Ico x.val m ⊆ Finset.range m :=
    fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
  calc
    _ = ∑ n ∈ Finset.Ico x.val m, dropAt w n := by
      unfold dropAt
      rw [Finset.sum_Ico_eq_sub _ x.isLt.le, Finset.sum_range_sub', Finset.sum_range_sub']
      have hm : padded w m = 0 := by simp [padded]
      have hx : padded w x.val = w x := by simp [padded, x.isLt]
      rw [hm, hx]
      ring
    _ = ∑ n ∈ Finset.Ico x.val m, dropAt w n *
        (initial m n).indicator (fun _ => 1) x := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [indicator_of_mem (show x ∈ initial m n from (Finset.mem_Ico.mp hn).1), mul_one]
    _ = _ := by
      refine Finset.sum_subset hsub fun n hn h => ?_
      have hnot : x ∉ initial m n :=
        fun hx => h (Finset.mem_Ico.mpr ⟨hx, Finset.mem_range.mp hn⟩)
      rw [indicator_of_notMem hnot, mul_zero]


/-- Finite layer cake in every coordinate, without any positivity
assumption on the line lengths and without a division by their sizes. -/
theorem comparison_of_prefixes {E : Set (Cell d m)}
    (hb : ∀ Q : Fin d → Set (Fin m), (∀ j, IsLowerSet (Q j)) →
      BoxComparison E (monoTensor (fun j => (Q j).indicator (fun _ => 1))))
    (w : Fin d → Fin m → ℝ) (hw : ∀ j, Antitone (w j)) (hn : ∀ j i, 0 ≤ w j i) :
    BoxComparison E (monoTensor w) := by
  let T := Fintype.piFinset (fun _ : Fin d => Finset.range m)
  let c (k : Fin d → ℕ) := ∏ j, dropAt (w j) (k j)
  let W (k : Fin d → ℕ) :=
    monoTensor (fun j => (initial m (k j)).indicator (fun _ => 1))
  have he : monoTensor w = fun x => ∑ k ∈ T, c k * W k x := by
    funext x
    calc
      _ = ∏ j, ∑ n ∈ Finset.range m, dropAt (w j) n *
          (initial m n).indicator (fun _ => 1) (x j) :=
        Finset.prod_congr rfl fun j _ => prefix_decomposition (w j) (x j)
      _ = _ := by
        rw [Finset.prod_univ_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [he]
  refine BoxComparison.sum T (fun k x => c k * W k x) ?_
  intro k _
  have hc : 0 ≤ c k :=
    Finset.prod_nonneg fun j _ => dropAt_nonneg (hw j) (hn j) _
  exact (hb (fun j => initial m (k j)) (fun _ => initial_lower _ _)).smul hc

end JointEntropy.Grid
end

