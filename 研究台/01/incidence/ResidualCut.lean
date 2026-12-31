/-
SPDX-License-Identifier: Apache-2.0
Combining a five-block residual with an Erdős–Gallai cut for its pair shadow.
-/
import Conjectures.SteinerFourFiveTwentyOne.ArbitraryUniverseResidualCertificate
import Conjectures.MolsTen.ErdosGallaiSubsetInequality

open Finset
namespace ResidualCut

variable {n : ℕ}

def load (R : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (R.filter (fun B => i ∈ B)).card

def shadow (R : Finset (Finset (Fin n))) (i j : Fin n) : Bool :=
  decide (j ≠ i ∧ ∃ B ∈ R, i ∈ B ∧ j ∈ B)

def linear (R : Finset (Finset (Fin n))) : Prop :=
  ∀ B ∈ R, ∀ C ∈ R, B ≠ C → (B ∩ C).card ≤ 1

/-- Neighbours of i are disjoint k-tuples, one per block through i. -/
theorem neighbor_count (k : ℕ) (R : Finset (Finset (Fin n)))
    (sz : ∀ B ∈ R, B.card = k + 1) (lin : linear R) (i : Fin n) :
    (univ.filter (fun j => shadow R i j = true)).card = k * load R i := by
  let I := R.filter (fun B => i ∈ B)
  have eq : univ.filter (fun j => shadow R i j = true) =
      I.biUnion (fun B => B.erase i) := by
    ext j
    simp only [shadow, decide_eq_true_eq, mem_filter, mem_univ, true_and, mem_biUnion,
      mem_erase, I]
    constructor
    · rintro ⟨ne, B, hb, hi, hj⟩
      exact ⟨B, ⟨hb, hi⟩, ne, hj⟩
    · rintro ⟨B, ⟨hb, hi⟩, ne, hj⟩
      exact ⟨ne, B, hb, hi, hj⟩
  have dis : (I : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase i) := by
    intro B hb C hc ne
    obtain ⟨b, ib⟩ := mem_filter.mp hb
    obtain ⟨c, ic⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro j hj gj
    obtain ⟨ji, jb⟩ := mem_erase.mp hj
    exact ji (card_le_one.mp (lin B b C c ne) j (mem_inter.mpr ⟨jb, (mem_erase.mp gj).2⟩)
      i (mem_inter.mpr ⟨ib, ic⟩))
  rw [eq, card_biUnion dis]
  calc
    _ = ∑ _ ∈ I, k := by
      apply sum_congr rfl
      intro B hb
      obtain ⟨b, ib⟩ := mem_filter.mp hb
      rw [card_erase_of_mem ib, sz B b, Nat.add_sub_cancel]
    _ = _ := by simp [I, load, Nat.mul_comm]

/-- A subset test, for any linear uniform family. -/
theorem shadow_cut (k : ℕ) (R : Finset (Finset (Fin n)))
    (sz : ∀ B ∈ R, B.card = k + 1) (lin : linear R) (S : Finset (Fin n)) :
    ∑ i ∈ S, k * load R i ≤ S.card * (S.card - 1) +
      ∑ i ∈ univ \ S, min (k * load R i) S.card := by
  have symm : ∀ i j, shadow R i j = shadow R j i := by
    intro i j
    simp only [shadow, ne_eq, eq_comm (a := i) (b := j), and_comm (a := i ∈ _)]
  have noLoops : ∀ i, shadow R i i = false := by simp [shadow]
  have h := Conjectures.MolsTen.ErdosGallaiSubsetInequality n (shadow R) S symm noLoops
  simp_rw [neighbor_count k R sz lin] at h
  exact h

/-- Sum the integer supporting line to x(x-1), not the real Jensen bound. -/
theorem pair_cut (R : Finset (Finset (Fin n))) (lin : linear R)
    (S : Finset (Fin n)) (q : ℕ) :
    2 * q * (∑ i ∈ S, load R i) ≤
      S.card * (S.card - 1) + R.card * (q * (q + 1)) := by
  have dbl : (∑ i ∈ S, load R i) = ∑ B ∈ R, (S ∩ B).card := by
    simp only [load, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    rw [← card_filter]
    congr 1
  let F := fun B : Finset (Fin n) => (S ∩ B).offDiag
  have dis : (R : Set (Finset (Fin n))).PairwiseDisjoint F := by
    intro B hb C hc ne
    apply disjoint_left.mpr
    intro z hz gz
    obtain ⟨bx, by', hne⟩ := mem_offDiag.mp hz
    obtain ⟨cx, cy, _⟩ := mem_offDiag.mp gz
    exact hne (card_le_one.mp (lin B hb C hc ne)
      z.1 (mem_inter.mpr ⟨(mem_inter.mp bx).2, (mem_inter.mp cx).2⟩)
      z.2 (mem_inter.mpr ⟨(mem_inter.mp by').2, (mem_inter.mp cy).2⟩))
  have bound : ∑ B ∈ R, (F B).card ≤ S.card * (S.card - 1) := by
    have sub : R.biUnion F ⊆ S.offDiag := by
      intro z hz
      obtain ⟨B, _, h⟩ := mem_biUnion.mp hz
      obtain ⟨u,v,w⟩ := mem_offDiag.mp h
      exact mem_offDiag.mpr ⟨(mem_inter.mp u).1, (mem_inter.mp v).1, w⟩
    rw [← card_biUnion dis, Nat.mul_sub_left_distrib, mul_one, ← offDiag_card]
    exact card_le_card sub
  have scalar (x : ℕ) : 2*q*x ≤ x*x-x + q*(q+1) := by
    have hx : x ≤ x*x := by nlinarith
    rcases le_or_gt x q with h | h
    · nlinarith [Nat.sub_add_cancel hx, sq_nonneg ((q : ℤ) - x)]
    · nlinarith [Nat.sub_add_cancel hx,
        mul_nonneg (show (0 : ℤ) ≤ x-q by omega) (show (0 : ℤ) ≤ x-q-1 by omega)]
  rw [dbl, mul_sum]
  calc
    _ ≤ ∑ B ∈ R, ((F B).card + q*(q+1)) := by
      apply sum_le_sum
      intro B _
      rw [show F B = (S ∩ B).offDiag by rfl, offDiag_card]
      exact scalar _
    _ ≤ _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]; exact Nat.add_le_add_right bound _

def slice (P : Finset (Finset (Fin n))) (N A : Finset (Fin n)) :=
  P.filter (fun B => A ⊆ B ∧ ∀ z ∈ N \ A, z ∉ B)

def residual (P : Finset (Finset (Fin n))) (N A : Finset (Fin n)) :=
  (slice P N A).image (fun B => B \ A)

/-- Anchor two points, forbid any others, and test the residual loads.
    No assumption that a perfect Steiner system exists. -/
theorem residual_cut (P : Finset (Finset (Fin n))) (N A : Finset (Fin n))
    (five : ∀ B ∈ P, B.card = 5)
    (limited : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3)
    (sub : A ⊆ N) (two : A.card = 2) :
    (residual P N A).card = (slice P N A).card ∧
    (∀ i ∈ N, load (residual P N A) i = 0) ∧
    (∀ (S : Finset (Fin n)) (q : ℕ),
      2 * q * (∑ i ∈ S, load (residual P N A) i) ≤
        S.card * (S.card - 1) + (slice P N A).card * (q * (q + 1))) ∧
    ∀ S : Finset (Fin n),
      ∑ i ∈ S, 2 * load (residual P N A) i ≤ S.card * (S.card - 1) +
        ∑ i ∈ univ \ S, min (2 * load (residual P N A) i) S.card := by
  obtain ⟨cnt, sizes, inter⟩ :=
    (Conjectures.SteinerFourFiveTwentyOne.ArbitraryUniverseResidualCertificate n P
      five limited).2.2 N A sub (by omega)
  rw [two] at sizes inter
  refine ⟨cnt, ?_, ?_, shadow_cut 2 (residual P N A) (fun B hb => (sizes B hb).1) inter⟩
  · intro i hi
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    exact (sizes B (mem_filter.mp hb).1).2 i hi (mem_filter.mp hb).2
  · intro S q
    rw [← show (residual P N A).card = (slice P N A).card from cnt]
    exact pair_cut (residual P N A) inter S q

end ResidualCut
