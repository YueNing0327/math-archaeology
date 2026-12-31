/-
SPDX-License-Identifier: Apache-2.0
A fixed positive output alphabet. Include 1 by convention even when
there is no obstruction of order at least two.
-/
import Classification
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice.Nat

open Finset Function
noncomputable section
namespace CubeTest

variable {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ)

def orders : Set ℕ :=
  {k | k = 1 ∨ (2 ≤ k ∧ Obstruction (Fin k) p)}

def q : ℕ := sSup (orders p)

theorem limits (hn : 2 ≤ Fintype.card I) (k : ℕ) (h : k ∈ orders p) :
    k ≤ Nat.log 2 (Fintype.card I) := by
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  rcases h with h|⟨hk,X,Y,fX,fY,R,m,e,b,pm⟩
  · rwa [h,pow_one]
  · have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
    simpa using (R.threshold p pm m e b).1

theorem log_bound (hn : 2 ≤ Fintype.card I) :
    q p ≤ Nat.log 2 (Fintype.card I) :=
  csSup_le (show (orders p).Nonempty from ⟨1,Or.inl rfl⟩) (limits p hn)

theorem q_iff {k : ℕ} (hk : 2 ≤ k) (n : Fintype.card I = 2 ^ k) :
    q p = k ↔ ∃ (f : I ≃ (Fin k → Bool)) (W : Fin k → Law Bool),
      ∀ i, p i = ∏ j, (W j).w (f i j) := by
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have hn : 2 ≤ Fintype.card I := by
    rw [n]
    exact le_self_pow₀ (by norm_num) (by omega)
  have b : BddAbove (orders p) := ⟨_,limits p hn⟩
  rw [← threshold_iff p (J := Fin k) (by simpa using n)]
  constructor
  · intro e
    have t : q p ∈ orders p := Nat.sSup_mem ⟨1,Or.inl rfl⟩ b
    rw [e] at t
    exact (Or.resolve_left t (by omega)).2
  · intro a
    have maxOrder := log_bound p hn
    rw [n,Nat.log_pow Nat.one_lt_two] at maxOrder
    exact maxOrder.antisymm (le_csSup b (show k ∈ orders p from Or.inr ⟨hk,a⟩))

end CubeTest
