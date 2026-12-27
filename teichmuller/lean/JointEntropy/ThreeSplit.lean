import JointEntropy.ThreeDefs

/-! An invalid projection of a nonempty board must omit a grid index
strictly between two occupied columns. Cutting there gives two proper
subsets; no connectivity assumption on the board itself is made. -/

open Set
namespace JointEntropy.Grid.Three
variable {m : ℕ}

private theorem gap_witness {A : Board m} (hne : A.Nonempty) (hv : ¬valid (project A)) :
    ∃ (i : Fin 2) (j : Fin m), j ∉ project A i ∧
      (∃ x ∈ A, x i < j) ∧ (∃ y ∈ A, j < y i) := by
  by_contra! h
  apply hv
  intro i
  refine ⟨hne.image _, ordConnected_iff.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ j hj
  by_contra hmiss
  have hxj : x i < j :=
    lt_of_le_of_ne hj.1 (fun he => hmiss ⟨x,hx,he⟩)
  have hjy : j < y i :=
    lt_of_le_of_ne hj.2 (fun he => hmiss ⟨y,hy,he.symm⟩)
  exact (h i j hmiss ⟨x,hx,hxj⟩ y hy).not_gt hjy

/-- Induction by board cardinality, stopping exactly when every
one-dimensional projection is a nonempty interval. -/
theorem split_induction [NeZero m] (P : Board m → Prop) (he : P ∅)
    (hr : ∀ A, valid (project A) → P A)
    (hs : ∀ (A : Board m) (i : Fin 2) (j : Fin m), j ∉ project A i →
      P {x | x ∈ A ∧ x i < j} → P {x | x ∈ A ∧ j < x i} → P A) :
    ∀ A, P A := by
  suffices H : ∀ n : ℕ, ∀ A : Board m, A.ncard = n → P A from fun A => H _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard
    rcases eq_empty_or_nonempty A with rfl | hne
    · exact he
    by_cases hv : valid (project A)
    · exact hr A hv
    obtain ⟨i,j,hgap,⟨x,hx,hxj⟩,⟨y,hy,hjy⟩⟩ := gap_witness hne hv
    have hleft : {z | z ∈ A ∧ z i < j} ⊂ A :=
      ⟨fun _ hz => hz.1, fun h => hjy.not_ge (h hy).2.le⟩
    have hright : {z | z ∈ A ∧ j < z i} ⊂ A :=
      ⟨fun _ hz => hz.1, fun h => hxj.not_ge (h hx).2.le⟩
    exact hs A i j hgap (ih _ ((ncard_lt_ncard hleft).trans_eq hcard) _ rfl)
      (ih _ ((ncard_lt_ncard hright).trans_eq hcard) _ rfl)

end JointEntropy.Grid.Three
