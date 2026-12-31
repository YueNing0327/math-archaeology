/-
SPDX-License-Identifier: Apache-2.0
Verification-depth reduction and an orientation characterization for one erasure.
Developed with OpenAI Codex.
-/
import Obstruction

namespace DeskSeparation
open Finset

section Truncation
variable {X : Type}

/-- Only samples that are *larger* than a legal message are tested. -/
def LargeCover (G : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X) (dec : Sample X → X → Bool),
    ∀ S, (∃ h ∈ G, ∀ x b, (x,b) ∈ S → h x = b) → k < S.card →
      enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b

/-- No saturation hypothesis is needed. Alter only outputs that could not have
won any larger sample, then send each small sample unchanged. -/
theorem comp_iff_large (G : Set (X → Bool)) (k : ℕ) : Comp G k ↔ LargeCover G k := by
  classical
  constructor
  · rintro ⟨enc,dec,h⟩
    exact ⟨enc,dec,fun s hs _ => h s hs⟩
  rintro ⟨enc,dec,h⟩
  let agrees (u : Sample X) (f : X → Bool) := ∀ i b, (i,b) ∈ u → f i = b
  let extend (u : Sample X) : X → Bool :=
    if good : ∃ f, agrees u f then good.choose else fun _ => false
  let dec' (u : Sample X) := if agrees u (dec u) then dec u else extend u
  refine ⟨fun s => if s.card ≤ k then s else enc s,dec',?_⟩
  intro s hs
  by_cases small : s.card ≤ k
  · simp only [small, ↓reduceIte]
    refine ⟨Subset.rfl,True.intro,?_⟩
    change agrees s (dec' s)
    by_cases good : agrees s (dec s)
    · simp only [dec',good,↓reduceIte]
    · obtain ⟨g,_,hg⟩ := hs
      have ex : ∃ f, agrees s f := ⟨g,hg⟩
      simp only [dec',good,extend,ex,↓reduceIte]
      exact ex.choose_spec
  · obtain ⟨sub,sz,hf⟩ := h s hs (lt_of_not_ge small)
    have good : agrees (enc s) (dec (enc s)) := fun i b hi => hf i b (sub hi)
    simp only [small,↓reduceIte]
    refine ⟨sub,sz,?_⟩
    simpa only [dec',good,↓reduceIte] using hf

end Truncation

section Local
variable {X V : Type} (val : V → X → Bool)

def source (p : Arrows val) (z : X × Bool) := p.src z.1 z.2

theorem distinct_sources (p : Arrows val) : Function.Injective (source val p) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  change p.src i b = p.src j c at eq
  by_cases h : i = j
  · subst j
    have hb := (p.points i b).1
    rw [eq,(p.points i c).1] at hb
    rw [hb]
  · exact False.elim (p.separate i j h b c eq)

variable [Fintype X] [Fintype V] [DecidableEq X]

omit [DecidableEq X] in
theorem fill_root (p : Arrows val) (hsat : Fintype.card V = Fintype.card (Key X)) :
    ∃ own : Key X → V, Function.Bijective own ∧ ∀ i b, own (some (i,b)) = p.src i b := by
  have miss : ¬ Function.Surjective (source val p) := by
    intro hs
    have hi := Fintype.card_le_of_surjective (source val p) hs
    rw [hsat] at hi
    simp [Key] at hi
  unfold Function.Surjective at miss
  obtain ⟨root,hr⟩ := not_forall.mp miss
  let own (m : Key X) := m.elim root (source val p)
  refine ⟨own,(Fintype.bijective_iff_injective_and_card own).mpr ⟨?_,hsat.symm⟩,fun _ _ => rfl⟩
  intro m n h
  cases m with
  | none =>
    cases n with
    | none => rfl
    | some z => exact False.elim (hr ⟨z,h.symm⟩)
  | some z =>
    cases n with
    | none => exact False.elim (hr ⟨z,h⟩)
    | some t => exact congrArg some (distinct_sources val p h)

theorem local_of_arrows (p : Arrows val) (hsat : Fintype.card V = Fintype.card (Key X)) :
    ∃ dec, LocalCover val dec := by
  obtain ⟨own,bij,src⟩ := fill_root val p hsat
  refine ⟨val ∘ own,?_⟩
  intro x D hD
  obtain ⟨m,rfl⟩ := bij.surjective x
  cases m with
  | none => exact ⟨none, empty_subset _,fun _ _ => rfl⟩
  | some z =>
    obtain ⟨i,b⟩ := z
    by_cases hi : i ∈ D
    · refine ⟨some (i,b),?_,fun _ _ => rfl⟩
      rw [src]
      exact singleton_subset_iff.mpr ((mem_obs ..).mpr ⟨hi,(p.points i b).1⟩)
    · have heq : D = univ.erase i := by
        rcases hD with rfl|⟨j,rfl⟩
        · exact False.elim (hi (mem_univ i))
        · have h : i = j := by simpa using hi
          rw [h]
      subst D
      rw [src]
      obtain ⟨_,y,⟨ne,same⟩,opp⟩ := p.points i b
      obtain ⟨n,hn⟩ := bij.surjective y
      refine ⟨n,?_,fun j hj => ?_⟩
      · cases n with
        | none => exact empty_subset _
        | some z =>
          obtain ⟨j,c⟩ := z
          rw [src] at hn
          have hji : j ≠ i := by
            intro e
            subst j
            by_cases h : c = b
            · subst c; exact ne hn
            · have ec : c = !b := by cases c <;> cases b <;> simp_all
              rw [ec] at hn
              exact opp hn
          refine singleton_subset_iff.mpr ((mem_obs ..).mpr ⟨mem_erase.mpr ⟨hji,mem_univ _⟩,?_⟩)
          rw [same j hji,← hn,(p.points j c).1]
      · simp only [Function.comp_apply,hn]
        exact (same j (mem_erase.mp hj).1).symm

theorem local_iff_arrows (hinj : Function.Injective val)
    (hsat : Fintype.card V = Fintype.card (Key X)) :
    (∃ dec, LocalCover val dec) ↔ Nonempty (Arrows val) :=
  ⟨fun ⟨_,hc⟩ => arrows_of_local val hinj hsat hc,
   fun ⟨p⟩ => local_of_arrows val p hsat⟩
end Local

#print axioms comp_iff_large
#print axioms local_iff_arrows
end DeskSeparation
