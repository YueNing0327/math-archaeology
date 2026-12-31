/-
SPDX-License-Identifier: Apache-2.0
Cross-desk specialization and one-readout subcode. Candidate ranking is not used here.
-/
import Conjectures.MolsTen.SumsetIntegerLowerBound
import Conjectures.Goldbach.AcantIntsumG2
import Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate
import Conjectures.MolsTen.ShannonProductIndependentSetCertificate

namespace DeskTransfer
open Finset

/-- This is the MolsTen target, solved solely by the Goldbach result. -/
theorem toMols : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty →
    A.card + B.card - 1 ≤ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 + p.2)).card :=
  Conjectures.Goldbach.AcantIntsumG2

/-- Conversely the Goldbach target is solved solely by the MolsTen result. -/
theorem toGoldbach : (by
  classical
  exact ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty →
    A.card + B.card - 1 ≤ ((A ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2)).card) :=
  Conjectures.MolsTen.SumsetIntegerLowerBound

/-- The two-relation, two-alphabet theorem implies the one-relation version. -/
theorem toShannon : ∀ (α : Type) (R : α → α → Prop) (I J : Finset α),
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b) →
    (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ R a b) →
    (I ×ˢ J).card = I.card * J.card ∧
    (∀ p ∈ I ×ˢ J, ∀ q ∈ I ×ˢ J, p ≠ q →
      ¬ ((p.1 = q.1 ∨ R p.1 q.1) ∧ (p.2 = q.2 ∨ R p.2 q.2))) ∧
    (∀ a ∈ I, ∀ b ∈ J, (a, b) ∈ I ×ˢ J) := by
  classical
  intro α R I J hI hJ
  obtain ⟨hcard,hind,_,_,hmem⟩ :=
    Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate α α R R I J hI hJ
  exact ⟨hcard,hind,hmem⟩

variable {α β : Type}

def independent {γ : Type} (R : γ → γ → Prop) (I : Finset γ) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ R u v

def joint (R : α → α → Prop) (S : β → β → Prop) (p q : α × β) : Prop :=
  (p.1 = q.1 ∨ R p.1 q.1) ∧ (p.2 = q.2 ∨ S p.2 q.2)

def admissible (R : α → α → Prop) (S : β → β → Prop)
    (K : Finset α) (L : Finset β) (h : α × β → ℤ) (C : Finset (α × β)) : Prop :=
  C ⊆ K ×ˢ L ∧ independent (fun p q => joint R S p q ∨ h p = h q) C

def sizes (R : α → α → Prop) (S : β → β → Prop)
    (K : Finset α) (L : Finset β) (h : α × β → ℤ) : Set ℕ :=
  {n | ∃ C, admissible R S K L h C ∧ C.card = n}

/-- The receiver may get either the product channel or one integer readout.
For fixed independent component pools a largest simultaneous subcode has one
representative per distinct readout. The readout can be nonlinear. -/
theorem exact_readout {R : α → α → Prop} {S : β → β → Prop}
    {K : Finset α} {L : Finset β} (hK : independent R K) (hL : independent S L)
    (h : α × β → ℤ) : IsGreatest (sizes R S K L h) (((K ×ˢ L).image h).card) := by
  classical
  have hprod : independent (joint R S) (K ×ˢ L) :=
    (Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate α β R S K L hK hL).2.1
  constructor
  · obtain ⟨C,hC,hInj,hIm⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (↑(K ×ˢ L) : Set (α × β)) ((K ×ˢ L).image h)
      (f := h) (by rw [coe_image]; exact Set.surjOn_image _ _)
    refine ⟨C, ⟨fun _ hp => hC hp, ?_⟩, ?_⟩
    · intro p hp q hq ne difference
      exact difference.elim (hprod p (hC hp) q (hC hq) ne)
        (fun same => ne (hInj hp hq same))
    · rw [← hIm, card_image_of_injOn hInj]
  · rintro _ ⟨C,⟨sub,ind⟩,rfl⟩
    have inj : Set.InjOn h C := by
      intro p hp q hq eq
      by_contra neq
      exact ind p hp q hq neq (Or.inr eq)
    exact (card_image_of_injOn inj).symm.le.trans (card_le_card (image_mono h sub))

def addReadout (f : α → ℤ) (g : β → ℤ) (p : α × β) := f p.1 + g p.2

/-- Integer labels need not be injective. Only their distinct values enter
the lower bound; the exact optimum counts their distinct sums. -/
theorem additive_readout {R : α → α → Prop} {S : β → β → Prop}
    {K : Finset α} {L : Finset β} (hK : independent R K) (hL : independent S L)
    (neK : K.Nonempty) (neL : L.Nonempty) (f : α → ℤ) (g : β → ℤ) :
    let Z := ((K.image f) ×ˢ (L.image g)).image (fun p : ℤ × ℤ => p.1 + p.2)
    IsGreatest (sizes R S K L (addReadout f g)) Z.card ∧
    (K.image f).card + (L.image g).card - 1 ≤ Z.card := by
  intro Z
  have eq : (K ×ˢ L).image (addReadout f g) = Z := by
    ext z
    simp only [Z, mem_image, Prod.exists, mem_product, addReadout]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
      exact ⟨f a,g b,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩
    · rintro ⟨_,_,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩
      exact ⟨a,b,⟨ha,hb⟩,rfl⟩
  constructor
  · rw [← eq]
    exact exact_readout hK hL _
  · exact Conjectures.MolsTen.SumsetIntegerLowerBound _ _ (neK.image f) (neL.image g)

end DeskTransfer
