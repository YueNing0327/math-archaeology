/-
SPDX-License-Identifier: Apache-2.0
Cross-desk bridge for finite labelled samples; independent of any open conjecture.
-/
import Conjectures.SampleCompression.ClassSizeCapacityBound
import Conjectures.ZeroErrorCodes.FractionalCliqueCoverCertificate

open Finset
open scoped Classical

noncomputable section
namespace FractionalCapacity

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Family (X : Type) := Finset (Sample X)
variable {X : Type}

def Fits (f : X → Bool) (S : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ S → f x = b

def Conflict (S R : Sample X) : Prop :=
  ∃ x b c, (x,b) ∈ S ∧ (x,c) ∈ R ∧ b ≠ c

def wins (F : Family X) (T : Sample X) (f : X → Bool) : Family X :=
  F.filter fun S => T ⊆ S ∧ Fits f S

/-- The cliques need only cover eligible samples, i.e. rows in F containing T.
    No integrality or disjointness is assumed; s = 0 is legal on empty fibres. -/
structure Cover (F : Family X) (T : Sample X) where
  s : ℕ
  C : Fin s → Family X
  w : Fin s → ℚ
  clique : ∀ i, ∀ S ∈ C i, ∀ R ∈ C i, S ≠ R → Conflict S R
  nonneg : ∀ i, 0 ≤ w i
  cover : ∀ S ∈ F, T ⊆ S → 1 ≤ ∑ i, if S ∈ C i then w i else 0

def Cover.bound {F : Family X} {T : Sample X} (c : Cover F T) : ℕ :=
  ⌊∑ i, c.w i⌋₊

theorem no_conflict {S R : Sample X} {f : X → Bool}
    (hS : Fits f S) (hR : Fits f R) : ¬ Conflict S R := by
  rintro ⟨x,b,c,hb,hc,hbc⟩
  exact hbc ((hS x b hb).symm.trans (hR x c hc))

/-- Fractional weighted conflict-cliques give an integer bound for each decoder. -/
theorem wins_le {F : Family X} {T : Sample X} (c : Cover F T) (f : X → Bool) :
    (wins F T f).card ≤ c.bound := by
  let V := ↥(wins F T f)
  let C (i : Fin c.s) : Finset V := univ.filter fun S => S.val ∈ c.C i
  have mem (i : Fin c.s) (S : V) : S ∈ C i ↔ S.val ∈ c.C i := by simp [C]
  have good (S : V) : S.val ∈ F ∧ T ⊆ S.val ∧ Fits f S.val := mem_filter.mp S.property
  have h := Conjectures.ZeroErrorCodes.FractionalCliqueCoverCertificate
    V (fun S R => Conflict S.val R.val) univ c.s C c.w
    (fun S _ R _ _ => no_conflict (good S).2.2 (good R).2.2)
    (fun i S hS R hR hne => c.clique i _ ((mem i S).mp hS) _ ((mem i R).mp hR)
      (fun he => hne (Subtype.ext he))) c.nonneg
    (fun S => by simp only [mem]; exact c.cover _ (good S).1 (good S).2.1)
  apply Nat.le_floor
  simpa only [V, card_univ, Fintype.card_coe] using h

/-- Works for any menu K, e.g. keys of lengths from 0 to k, and any number
    of side labels per key. A row is counted at most once on the left. -/
theorem menu_bound (F K : Family X) (slot : Sample X → ℕ)
    (c : ∀ T ∈ K, Cover F T)
    (dec : ∀ T, Fin (slot T) → X → Bool)
    (serve : ∀ S ∈ F, ∃ T ∈ K, T ⊆ S ∧ ∃ j, Fits (dec T j) S) :
    F.card ≤ ∑ T ∈ K.attach, slot T.val * (c T.val T.property).bound := by
  let B (T : Sample X) := univ.biUnion fun j : Fin (slot T) => wins F T (dec T j)
  have sub : F ⊆ K.attach.biUnion (fun T => B T.val) := by
    intro S hS
    obtain ⟨T,hT,hTS,j,hj⟩ := serve S hS
    exact mem_biUnion.mpr ⟨⟨T,hT⟩, mem_attach _ _,
      mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hS,hTS,hj⟩⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro T _
  calc
    (B T.val).card ≤ ∑ j, (wins F T.val (dec T.val j)).card := card_biUnion_le
    _ ≤ ∑ _j : Fin (slot T.val), (c T.val T.property).bound :=
      sum_le_sum fun _ _ => wins_le _ _
    _ = _ := by simp

variable [Fintype X]

def cap (F : Family X) (T : Sample X) : ℕ :=
  univ.sup fun f : X → Bool => (wins F T f).card

def keys (X : Type) [Fintype X] (k : ℕ) : Family X :=
  (univ : Sample X).powersetCard k

def size (H : Set (X → Bool)) : ℕ :=
  (univ.filter fun f => f ∈ H).card

def budget (F : Family X) (k : ℕ) (c : ∀ T ∈ keys X k, Cover F T) : ℕ :=
  ∑ T ∈ (keys X k).attach, (c T.val T.property).bound

/-- The floor is taken before summing. Only keys of size exactly k are used.
    No compression scheme is assumed: this is a bound on the size of H. -/
theorem class_bound (H : Set (X → Bool)) (m k : ℕ) (F : Family X)
    (hv : ∀ S ∈ F, (∃ h ∈ H, Fits h S) ∧ S.card = m)
    (c : ∀ T ∈ keys X k, Cover F T) :
    F.card * m.choose k ≤ size H * budget F k c ∧
    (budget F k c < F.card → m.choose k < size H) := by
  have h : F.card * m.choose k ≤ size H * (∑ T ∈ keys X k, cap F T) ∧
      (size H ≤ m.choose k → F.card ≤ ∑ T ∈ keys X k, cap F T) :=
    Conjectures.SampleCompression.ClassSizeCapacityBound X H m k F hv
  have b : (∑ T ∈ keys X k, cap F T) ≤ budget F k c := by
    rw [← Finset.sum_attach]
    refine sum_le_sum fun T _ => ?_
    exact Finset.sup_le fun f _ => wins_le (c T.val T.property) f
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ b),
    fun lt => lt_of_not_ge fun hs => (not_le_of_gt lt) ((h.2 hs).trans b)⟩

end FractionalCapacity
