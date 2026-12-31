/-
SPDX-License-Identifier: Apache-2.0
Descend the diagnostic to any field of characteristic two, even imperfect fields.
No algebraic-closure assumption is placed on the input matrix coefficients here.
-/
import Noisy

namespace DeskChart

open scoped Classical
variable {ι J : Type*} {K : Type} [Field K]

noncomputable def liftMat (K : Type) [Field K] : Mat K →+* Mat (AlgebraicClosure K) :=
  (algebraMap K (AlgebraicClosure K)).mapMatrix

theorem lift_zero (A : Mat K) : liftMat K A = 0 ↔ A = 0 := by
  constructor
  · intro eq
    ext i j
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun B => B i j) eq
  · intro eq; rw [eq,map_zero]

theorem read_lift (A B : Mat K) :
    readout (liftMat K A) (liftMat K B) = 0 ↔ readout A B = 0 := by
  unfold readout
  rw [← map_add, ← map_pow]
  change algebraMap K (AlgebraicClosure K) (((A+B)^2) 0 0) = 0 ↔ _
  exact map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective

variable [CharP K 2]

theorem weighted_exact (D : Plan ι J) (S : Set ι) (t : ℕ) :
    (∀ M : ι → Mat K, OnSupport S M → bad D M ≤ t → ∀ i j, M i * M j = 0) ↔
      ∀ f : ι → Bool, Splits S f → t < cut D S f := by
  constructor
  · intro sound f hf
    obtain ⟨M,good,e,fail⟩ := realize_cut (K:=K) D S f hf
    exact lt_of_not_ge fun l => fail (sound M good (e.le.trans l))
  · intro cap M good budget i j
    let L := fun i => liftMat K (M i)
    have onL : OnSupport S L := by
      constructor
      · intro i
        unfold L
        rw [← map_pow,good.1 i,map_zero]
      · intro i
        simp only [L,ne_eq,lift_zero,good.2]
    have rl (j : J) : readout (L (D.left j)) (L (D.right j)) = 0 ↔
        readout (M (D.left j)) (M (D.right j)) = 0 :=
      read_lift _ _
    have cost : bad D L = bad D M := by simp only [bad,ne_eq,rl]
    apply (lift_zero _).mp
    rw [map_mul]
    exact (exact_threshold (K:=AlgebraicClosure K) D S t).mpr cap L onL
      (cost.le.trans budget) i j

theorem combination_any (M : ι → Mat K) (h : ∀ i, M i^2 = 0) :
    (∀ s : Finset ι, ∀ c : ι → K, (∑ i ∈ s, c i • M i)^2 = 0) ↔
      ∀ i j, M i * M j = 0 := by
  refine ⟨?_, all_combinations M⟩
  intro all i j
  by_cases z : M i = 0
  · simp [z]
  let L := fun i => liftMat K (M i)
  have hL : ∀ x, L x ^ 2 = 0 := by
    intro x
    unfold L
    rw [← map_pow,h x,map_zero]
  have nz : L i ≠ 0 := fun c => z ((lift_zero _).mp c)
  apply (lift_zero _).mp
  rw [map_mul]
  apply (anchor_iff L hL i nz).mp _ i j
  intro x
  apply (one_entry_iff (hL i) (hL x)).mpr
  unfold L
  by_cases eq : i = x
  · simp [eq,CharTwo.add_self_eq_zero]
  have sum : (M i + M x)^2 = 0 := by simpa [eq] using all {i,x} (fun _ => 1)
  rw [← map_add,← map_pow,sum,map_zero]

theorem noisy_any (D : Plan ι J) (S : Set ι) (unit : ∀ j ∈ D.rows, D.weight j = 1)
    (b e : ℕ) :
    (∃ test : Finset J → Finset J → Prop, ∀ M : ι → Mat K, OnSupport S M →
      ∀ lost reported, Observed D.rows (positives D M) lost reported b e →
        (test lost reported ↔ ∀ s : Finset ι, ∀ c : ι → K, (∑ i ∈ s, c i • M i)^2 = 0)) ↔
      ∀ f : ι → Bool, Splits S f → b + 2*e < cut D S f := by
  constructor
  · rintro ⟨test,ok⟩
    apply (weighted_exact (K:=K) D S (b+2*e)).mp
    intro M good l
    rw [← positives_card D unit M] at l
    obtain ⟨lost,reported,h0,h⟩ :=
      (confusion D.rows (positives D M) (Finset.filter_subset _ _) b e).mpr l
    obtain ⟨base,orig,ann⟩ := honest_axis (K:=K) S
    rw [← good_zero D ann] at h0
    exact (combination_any M good.1).mp
      ((ok M good lost reported h).mp ((ok base orig lost reported h0).mpr (all_combinations _ ann)))
  · intro cap
    refine ⟨fun _ r => r.card ≤ e,fun M good lost reported obs => ?_⟩
    rw [combination_any M good.1]
    constructor
    · intro h
      apply (weighted_exact (K:=K) D S (b+2*e)).mpr cap M good
      rw [← positives_card D unit M]
      apply (confusion D.rows (positives D M) (Finset.filter_subset _ _) b e).mp
      exact ⟨lost,reported,⟨obs.1,obs.2.1,obs.2.2.1,obs.2.2.2.1,by simpa using h⟩,obs⟩
    · intro ann
      have e' := obs.2.2.2.2
      simpa [good_zero D ann] using e'

end DeskChart
