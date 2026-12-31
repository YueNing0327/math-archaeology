/-
SPDX-License-Identifier: Apache-2.0
Two alternative readouts. Hall's theorem converts all cover bounds into a subcode.
-/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace DeskTransfer
open Finset
variable {X A B : Type} [DecidableEq A] [DecidableEq B]

/-- A code of size at least k, decodable from either of two readouts, exists iff every
joint cover by first or second values needs at least k values in total. -/
theorem twin_readout (P : Finset X) (f : X → A) (g : X → B) (k : ℕ) :
    (∃ T : Finset X, T ⊆ P ∧ k ≤ T.card ∧ Set.InjOn f T ∧ Set.InjOn g T) ↔
      ∀ (U : Finset A) (V : Finset B), (∀ p ∈ P, f p ∈ U ∨ g p ∈ V) → k ≤ U.card + V.card := by
  classical
  constructor
  · rintro ⟨T,sub,tk,fi,gi⟩ U V h
    let F := T.filter fun x => f x ∈ U
    let G := T.filter fun x => f x ∉ U
    have hF : F.card ≤ U.card := by
      rw [← card_image_of_injOn (fi.mono (show (F : Set X) ⊆ T from
        fun _ hp => (mem_filter.mp hp).1))]
      exact card_le_card (image_subset_iff.mpr fun _ hp => (mem_filter.mp hp).2)
    have hG : G.card ≤ V.card := by
      rw [← card_image_of_injOn (gi.mono (show (G : Set X) ⊆ T from
        fun _ hp => (mem_filter.mp hp).1))]
      apply card_le_card
      apply image_subset_iff.mpr
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact (h p (sub a)).resolve_left b
    have eq : F.card + G.card = T.card := card_filter_add_card_filter_not ..
    omega
  · intro hc
    let I := P.image f
    let N (i : I) := (P.filter fun x => f x = i.1).image g
    let D := range (I.card - k)
    let L (i : I) := (N i).disjSum D
    have hall : ∀ W : Finset I, W.card ≤ (W.biUnion L).card := by
      intro W
      rcases W.eq_empty_or_nonempty with e|⟨i,hi⟩
      · simp [e]
      let J := W.image Subtype.val
      have sub : J ⊆ I := image_subset_iff.mpr (fun x _ => x.property)
      have covers : ∀ p ∈ P, f p ∈ I \ J ∨ g p ∈ W.biUnion N := by
        intro p hp
        by_cases m : f p ∈ J
        · obtain ⟨a,ha,eq⟩ := mem_image.mp m
          exact Or.inr (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,eq.symm⟩,rfl⟩⟩)
        exact Or.inl (mem_sdiff.mpr ⟨mem_image_of_mem _ hp,m⟩)
      have bound := hc _ _ covers
      rw [card_sdiff_of_subset sub,show J.card = W.card from
        card_image_of_injective W Subtype.val_injective] at bound
      have nw : (W.biUnion N).card + D.card ≤ (W.biUnion L).card := by
        rw [← card_disjSum]
        apply card_le_card
        intro t ht
        rcases mem_disjSum.mp ht with ⟨b,hb,rfl⟩|⟨d,hd,rfl⟩
        · obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hb
          exact mem_biUnion.mpr ⟨a,ha,inl_mem_disjSum.mpr hb⟩
        exact mem_biUnion.mpr ⟨i,hi,inr_mem_disjSum.mpr hd⟩
      have wi : W.card ≤ I.card := by
        simpa only [Fintype.card_coe] using W.card_le_univ
      rw [show D.card = I.card-k from card_range _] at nw
      omega
    obtain ⟨pick,inj,legal⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    let J := univ.filter fun i : I => ∃ b, pick i = Sum.inl b
    let K := univ.filter fun i : I => ¬ ∃ b, pick i = Sum.inl b
    have bound : K.card ≤ D.card := by
      have sub : K.image pick ⊆ (∅ : Finset B).disjSum D := by
        apply image_subset_iff.mpr
        intro i hi
        rcases mem_disjSum.mp (legal i) with ⟨b,_,e⟩|⟨d,hd,e⟩
        · exact False.elim ((mem_filter.mp hi).2 ⟨b,e.symm⟩)
        rw [← e]
        exact inr_mem_disjSum.mpr hd
      simpa [card_image_of_injective K inj] using card_le_card sub
    have jk : k ≤ J.card := by
      have eq : J.card + K.card = (univ : Finset I).card := card_filter_add_card_filter_not ..
      rw [card_univ,Fintype.card_coe] at eq
      rw [show D.card = I.card-k from card_range _] at bound
      have ki : k ≤ I.card := by
        simpa using hc I ∅ (fun p hp => Or.inl (mem_image_of_mem _ hp))
      omega
    have ex (i : J) : ∃ p ∈ P, f p = i.1.1 ∧ pick i.1 = Sum.inl (g p) := by
      obtain ⟨b,hb⟩ := (mem_filter.mp i.property).2
      have nice := legal i.1
      rw [hb] at nice
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp nice : b ∈ N i.1)
      exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,hb⟩
    choose rep hrep hfg using ex
    have fi : Function.Injective (f ∘ rep) := fun i j h => Subtype.ext (Subtype.ext
      ((hfg i).1.symm.trans (h.trans (hfg j).1)))
    have gi : Function.Injective (g ∘ rep) := fun i j h => Subtype.ext (inj
      ((hfg i).2.trans ((congrArg Sum.inl h).trans (hfg j).2.symm)))
    have ri : Function.Injective rep := fun i j h => fi (congrArg f h)
    refine ⟨univ.image rep,image_subset_iff.mpr (fun i _ => hrep i),?_,?_,?_⟩
    · simpa only [card_image_of_injective _ ri,card_univ,Fintype.card_coe] using jk
    · intro p hp q hq h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact congrArg rep (fi h)
    · intro p hp q hq h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact congrArg rep (gi h)

lemma fiber_cover (P : Finset X) (f : X → A) (d : ℕ)
    (hf : ∀ a, (P.filter (fun x => f x = a)).card ≤ d)
    (U : Finset A) : (P.filter (fun x => f x ∈ U)).card ≤ U.card * d := by
  calc
    _ = ∑ a ∈ U, (P.filter fun x => f x = a).card :=
      (sum_card_fiberwise_eq_card_filter P U f).symm
    _ ≤ ∑ _a ∈ U, d := sum_le_sum (fun a _ => hf a)
    _ = _ := by simp

/-- The fiber multiplicity bound applies to any finite pool, including the
boundary of a label rectangle, and does not require distinct ordered pairs. -/
theorem twin_floor (P : Finset X) (f : X → A) (g : X → B) {k d : ℕ}
    (hd : 0 < d) (hk : k * d ≤ P.card)
    (hf : ∀ a, (P.filter (fun x => f x = a)).card ≤ d)
    (hg : ∀ b, (P.filter (fun x => g x = b)).card ≤ d) :
    ∃ T : Finset X, T ⊆ P ∧ k ≤ T.card ∧ Set.InjOn f T ∧ Set.InjOn g T := by
  apply (twin_readout P f g k).mpr
  intro U V cover
  have left := fiber_cover P f d hf U
  have right := fiber_cover P g d hg V
  have remain : (P.filter (fun x => f x ∉ U)).card ≤
      (P.filter (fun x => g x ∈ V)).card := by
    apply card_le_card
    intro x hx
    obtain ⟨xP,xU⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xP,(cover x xP).resolve_left xU⟩
  have tot := card_filter_add_card_filter_not (s := P) (fun x => f x ∈ U)
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.add_mul]
  omega

end DeskTransfer
