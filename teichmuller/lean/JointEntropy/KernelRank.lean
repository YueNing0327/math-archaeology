import JointEntropy.KernelDefs

/-! The deterministic counting argument in box-kernel.md §1.
No nonemptiness of a coordinate test or positivity of the dimension
is required. Ranks are arbitrary; no randomness enters this step. -/
noncomputable section
open Function Set
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {E : Set (Cell d m)} {Q : Fin d → Set (Fin m)} {σ : Rank d m}

private def Winner (Q : Fin d → Set (Fin m)) (σ : Rank d m) (x : Cell d m) : Prop :=
  ∀ j, x j ∈ Q j ∧ ∀ i ∈ Q j, σ j (x j) ≤ σ j i

private theorem win_of_winner {x : Cell d m} (hx : Winner Q σ x) : win Q σ x = 1 :=
  Finset.prod_eq_one fun j _ => ite_eq_left (hx j)

private theorem win_of_not_winner {x : Cell d m} (hx : ¬Winner Q σ x) : win Q σ x = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem winner_unique {x y : Cell d m} (hx : Winner Q σ x) (hy : Winner Q σ y) :
    x = y := by
  funext j
  exact (σ j).injective (le_antisymm ((hx j).2 _ (hy j).1) ((hy j).2 _ (hx j).1))

/-- Restrict E to the coordinate prefixes ending at the first Q-labels.
Within this retained set choose a tuple minimizing the sum of its ranks. -/
private theorem local_winner {x : Cell d m} (hx : x ∈ E) (hw : Winner Q σ x) :
    ∃ y ∈ E, Winner (enlarged E Q y) σ y := by
  let S := {y ∈ E | ∀ j, σ j (y j) ≤ σ j (x j)}
  let r (y : Cell d m) := ∑ j, (σ j (y j)).val
  have he : S.toFinset.Nonempty :=
    ⟨x, mem_toFinset.mpr ⟨hx, fun _ => le_rfl⟩⟩
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S.toFinset r he
  obtain ⟨hyE, hyx⟩ := mem_toFinset.mp hy
  refine ⟨y, hyE, fun j => ⟨Or.inl ?_, ?_⟩⟩
  · change update y j (y j) ∈ E
    rwa [update_eq_self]
  · rintro i (hi | hi)
    · by_contra! hlt
      let z := update y j i
      have weak (k : Fin d) : σ k (z k) ≤ σ k (y k) := by
        by_cases hk : k = j
        · subst k
          simpa only [z, update_self] using hlt.le
        · simp only [z, update_of_ne hk, le_refl]
      have hz : z ∈ S.toFinset :=
        mem_toFinset.mpr ⟨hi, fun k => (weak k).trans (hyx k)⟩
      have hstrict : r z < r y := by
        refine Finset.sum_lt_sum (fun k _ => weak k) ⟨j, Finset.mem_univ j, ?_⟩
        simpa only [z, update_self] using Fin.lt_def.mp hlt
      exact (hmin z hz).not_gt hstrict
    · exact (hyx j).trans ((hw j).2 _ hi)

/-- A global first tuple in E forces at least one local first tuple in E.
Other local first tuples may also occur and only improve the inequality. -/
theorem rank_bound (E : Set (Cell d m)) (Q : Fin d → Set (Fin m)) (σ : Rank d m) :
    weightSum (win Q σ) E ≤ weightSum (fun x => win (enlarged E Q x) σ x) E := by
  have hn (x : Cell d m) : 0 ≤ E.indicator (fun y => win (enlarged E Q y) σ y) x := by
    refine indicator_nonneg (fun y _ => ?_) x
    by_cases h : Winner (enlarged E Q y) σ y
    · exact (win_of_winner h).symm ▸ zero_le_one
    · exact (win_of_not_winner h).ge
  unfold weightSum
  by_cases he : ∃ x ∈ E, Winner Q σ x
  · obtain ⟨x, hx, hw⟩ := he
    obtain ⟨y, hy, hwin⟩ := local_winner hx hw
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun z _ hzx => ?_),
      indicator_of_mem hx, win_of_winner hw]
    · have h := Finset.single_le_sum (fun z _ => hn z) (Finset.mem_univ y)
      rwa [indicator_of_mem hy, win_of_winner hwin] at h
    · by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        exact win_of_not_winner fun h => hzx (winner_unique h hw)
      · exact indicator_of_notMem hz _
  · have hzero (z : Cell d m) : E.indicator (win Q σ) z = 0 := by
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        exact win_of_not_winner fun h => he ⟨z, hz, h⟩
      · exact indicator_of_notMem hz _
    rw [Finset.sum_eq_zero (fun z _ => hzero z)]
    exact Finset.sum_nonneg fun x _ => hn x

end JointEntropy.Grid
