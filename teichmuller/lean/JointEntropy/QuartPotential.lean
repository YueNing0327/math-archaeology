import JointEntropy.QuartDefs
import JointEntropy.StableStationary

/-! Two compatible sets of row prices on the three free axes. The
remaining internal rows have a sink. The potentials below avoid choosing
a decomposition or postulating optimal transition weights. -/
open Set Teichmuller
namespace JointEntropy.Grid.Quart

theorem drain (Q : Table 3) (hq : ∀ i j, i ≠ j → 0 < Q i j) :
    ∃ (r : Pt 3) (k : Fin 3), (∀ i, r i ∈ Icc 0 1) ∧ r k = 1 ∧
      ∀ i, (∑ j, r i * Q i j) = ∑ j, r j * Q j i := by
  obtain ⟨u,hu,h⟩ := Mix.stationary hq
  obtain ⟨k,hk⟩ := Finite.exists_max u
  refine ⟨fun i => u i / u k,k,fun i => ⟨(div_pos (hu i) (hu k)).le,
    (div_le_one (hu k)).mpr (hk i)⟩,div_self (hu k).ne',fun i => ?_⟩
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,h i]

private theorem three (k : Fin 3) (P : Fin 3 → Prop)
    (hk : P k) (hi : P (k.succAbove 0)) (hj : P (k.succAbove 1)) : ∀ x, P x := by
  intro x
  by_cases h : k = x
  · exact h ▸ hk
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  fin_cases i
  · exact hi
  · exact hj

theorem internal (A : Table 3) (hd : ∀ i, A i i = 0)
    (hp : ∀ i j, i ≠ j → 0 ≤ A i j + A j i)
    (ht : ∀ i j k, i≠j → j≠k → k≠i → 0 ≤ A i j + A j k + A k i) :
    ∃ f : Pt 3, ∀ i j, f i ≤ A i j+f j := by
  let f : Pt 3 := ![0,min (A 1 0) (A 1 2+A 2 0),min (A 2 0) (A 2 1+A 1 0)]
  refine ⟨f,?_⟩
  intro i j
  have p := hp 1 2 (by decide)
  have p' := hp 1 0 (by decide)
  have p'' := hp 2 0 (by decide)
  have t := ht 0 1 2 (by decide) (by decide) (by decide)
  have t' := ht 0 2 1 (by decide) (by decide) (by decide)
  fin_cases i <;> fin_cases j <;> norm_num [f,hd] <;> grind

theorem sink (k : Fin 3) (C : Table 3) (N D E : Pt 3) (hd : ∀ i, C i i = 0)
    (hp : ∀ i j, i≠j → 0 ≤ C i j + C j i)
    (h₁ : ∀ i j, i≠j → N i ≤ C i j + D j)
    (h₂ : ∀ i j, i≠j → D i ≤ C i j + E j)
    (h₃ : ∀ i, N i ≤ E i) (h₄ : ∀ i, D i ≤ E i) :
    ∃ f : Pt 3, (∀ i, N i ≤ f i ∧ f i ≤ E i) ∧
      ∀ i j, k ≠ i → f i ≤ C i j + f j := by
  let i := k.succAbove 0
  let j := k.succAbove 1
  have hki : k ≠ i := k.ne_succAbove 0
  have hkj : k ≠ j := k.ne_succAbove 1
  have hij : i ≠ j := fun e => (by decide : (0:Fin 2) ≠ 1) (Fin.succAbove_right_injective e)
  let f : Pt 3 := fun x => if x=k then E k else
    if x=i then max (N i) (N j-C j i) else max (N j) (N i-C i j)
  have fk : f k = E k := ite_eq_left rfl
  have fi : f i = max (N i) (N j-C j i) := by simp [f,hki.symm]
  have fj : f j = max (N j) (N i-C i j) := by simp [f,hkj.symm,hij.symm]
  have h₅ := h₁ i j hij
  have h₆ := h₁ j i hij.symm
  have h₇ := hp i j hij
  refine ⟨f,three k _ ?_ ?_ ?_,three k _ ?_ ?_ ?_⟩
  · rw [fk]; exact ⟨h₃ k,le_rfl⟩
  · rw [fi]; exact ⟨le_max_left _ _,max_le (h₃ i) (by linarith only [h₆,h₄ i])⟩
  · rw [fj]; exact ⟨le_max_left _ _,max_le (h₃ j) (by linarith only [h₅,h₄ j])⟩
  · exact fun _ h => (h rfl).elim
  · refine three k _ ?_ ?_ ?_
    · intro _
      rw [fi,fk]
      apply max_le <;> linarith only [h₆,h₂ i k hki.symm,h₁ i k hki.symm,h₄ k]
    · intro _; rw [hd,zero_add]
    · intro _; rw [fi,fj]; grind
  · refine three k _ ?_ ?_ ?_
    · intro _
      rw [fj,fk]
      apply max_le <;> linarith only [h₅,h₂ j k hkj.symm,h₁ j k hkj.symm,h₄ k]
    · intro _; rw [fi,fj]; grind
    · intro _; rw [hd,zero_add]

end JointEntropy.Grid.Quart
