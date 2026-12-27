import JointEntropy.PentLedger

/-! A potential on the support of a clear block. -/
noncomputable section
namespace JointEntropy.Five
open Finset
abbrev Costs := Fin 4 → Fin 4 → ℝ

structure ShortPrices (A : Costs) (N H : Fin 4 → ℝ) : Prop where
  diag : ∀ i, A i i = 0
  pair : ∀ i j, 0 ≤ A i j + A j i
  triple : ∀ i j k, 0 ≤ A i j + A j k + A k i
  path : ∀ i j k l, N i ≤ A i j + A j k + A k l + H l

private def edge (q : Flow) (i j : Fin 4) := i = j ∨ q (some i) (some j) ≠ 0

private theorem no_loop {q : Flow} (hm : Misses q) {i j k l : Fin 4}
    (a : edge q i j) (b : edge q j k) (c : edge q k l) (d : edge q l i)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    False := by
  let f : Fin 4 → Fin 4 := ![i,j,k,l]
  have hi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f] <;> grind
  let e : Order4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  obtain ⟨r,hr⟩ := hm e
  fin_cases r
  · exact (a.resolve_left hij) hr
  · exact (b.resolve_left hjk) hr
  · exact (c.resolve_left hkl) hr
  · exact (d.resolve_left hil.symm) hr

private def offers (q : Flow) (A : Costs) (H : Fin 4 → ℝ) (i : Fin 4) : Set ℝ :=
  (fun t : Fin 4 × Fin 4 × Fin 4 => A i t.1 + A t.1 t.2.1 + A t.2.1 t.2.2 + H t.2.2) ''
    {t | edge q i t.1 ∧ edge q t.1 t.2.1 ∧ edge q t.2.1 t.2.2}

theorem clear_potential {q : Flow} (hm : Misses q) {A : Costs} {N H : Fin 4 → ℝ}
    (s : ShortPrices A N H) :
    ∃ v : Fin 4 → ℝ, (∀ i, N i ≤ v i ∧ v i ≤ H i) ∧
      ∀ i j, q (some i) (some j) ≠ 0 → v i ≤ A i j + v j := by
  have refl (i) : edge q i i := Or.inl rfl
  have best (i) : ∃ z, IsLeast (offers q A H i) z :=
    by
      have hf : (offers q A H i).Finite := Set.Finite.image _ (Set.finite_univ.subset (Set.subset_univ _))
      have hn : (offers q A H i).Nonempty := ⟨_,⟨i,i,i⟩,⟨refl _,refl _,refl _⟩,rfl⟩
      obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image hf.toFinset id (by simpa using hn)
      exact ⟨z,hf.mem_toFinset.mp hz, fun y hy => hmin y (hf.mem_toFinset.mpr hy)⟩
  choose v hv using best
  have le {i j k l} (a : edge q i j) (b : edge q j k) (c : edge q k l) :
      v i ≤ A i j + A j k + A k l + H l := (hv i).2 ⟨⟨j,k,l⟩,⟨a,b,c⟩,rfl⟩
  refine ⟨v,fun i => ⟨?_,by simpa [s.diag] using le (refl i) (refl i) (refl i)⟩,?_⟩
  · obtain ⟨⟨j,k,l⟩,_,h⟩ := (hv i).1
    exact (s.path i j k l).trans_eq h
  intro i j hij
  have a : edge q i j := Or.inr hij
  obtain ⟨⟨k,l,r⟩,⟨b,c,d⟩,h⟩ := (hv j).1
  change edge q j k at b
  change edge q k l at c
  change edge q l r at d
  change A j k + A k l + A l r + H r = v j at h
  rw [← h]
  by_cases e : i = j
  · subst j; linarith only [le b c d,s.diag i]
  by_cases f : j = k
  · subst k; linarith only [le a c d,s.diag j]
  by_cases g : k = l
  · subst l; linarith only [le a b d,s.diag k]
  by_cases u : i = k
  · subst k; linarith only [le c d (refl _),s.diag r,s.pair i j]
  by_cases w : i = l
  · subst l; linarith only [le d (refl _) (refl _),s.diag r,s.triple i j k]
  by_cases z : j = l
  · subst l; linarith only [le a d (refl _),s.diag r,s.pair j k]
  have cases4 : ∀ i j k l r : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      r = i ∨ r = j ∨ r = k ∨ r = l := by decide
  rcases cases4 i j k l r e u w f z g with rfl|rfl|rfl|rfl
  · exact (no_loop hm a b c d e u w f z g).elim
  · linarith only [le a (refl _) (refl _),s.diag r,s.triple r k l]
  · linarith only [le a b (refl _),s.diag r,s.pair r l]
  · linarith only [le a b c,s.diag r]

def bill (A : Costs) (N H : Fin 4 → ℝ) : Flow
  | none, none => 0
  | none, some j => -N j
  | some i, none => H i
  | some i, some j => A i j

def totalNet (q c : Flow) := ∑ i, ∑ j, q i j * c i j

theorem clear_paid {q : Flow} (hq : Circulation q) (hm : Misses q)
    {A : Costs} {N H : Fin 4 → ℝ} (s : ShortPrices A N H) :
    0 ≤ totalNet q (bill A N H) := by
  obtain ⟨v,hv,he⟩ := clear_potential hm s
  let f : Node → ℝ := fun i => i.elim 0 v
  have h (i j : Node) : q i j * (f i - f j) ≤ q i j * bill A N H i j := by
    by_cases hz : q i j = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ (hq.nonneg _ _)
    cases i <;> cases j <;> simp [f,bill]
    · exact (hv _).1
    · exact (hv _).2
    · exact he _ _ hz
  have z : (∑ i, ∑ j, q i j * (f i - f j)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    rw [sum_comm (f := fun i j => q i j * f j)]
    simp_rw [← sum_mul,hq.balance,sub_self]
  exact z.ge.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)

theorem zero_paid {q : Flow} (hp : Pack q 0)
    {A : Costs} {N H : Fin 4 → ℝ} (s : ShortPrices A N H) :
    0 ≤ totalNet q (bill A N H) := by
  suffices aux : ∀ {r : Flow} {u : ℝ}, Pack r u → u = 0 → 0 ≤ totalNet r (bill A N H) from
    aux hp rfl
  intro r u h
  induction h with
  | clear hq hm => exact fun _ => clear_paid hq hm s
  | four => simp
  | add ha hb ia ib =>
    intro eq
    have a := ha.nonneg
    have b := hb.nonneg
    simpa only [totalNet,Pi.add_apply,add_mul,sum_add_distrib] using
      add_nonneg (ia (by linarith)) (ib (by linarith))
  | scale ht _ ih =>
    intro eq
    rcases mul_eq_zero.mp eq with h|h
    · simp [h,totalNet]
    simpa only [totalNet,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum] using
      mul_nonneg ht (ih h)

end JointEntropy.Five
