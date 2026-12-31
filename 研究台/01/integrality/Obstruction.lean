/-
SPDX-License-Identifier: Apache-2.0
A saturated one-message obstruction. Developed with OpenAI Codex.
-/
import Mathlib

namespace DeskSeparation
open Finset

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Key (X : Type) := Option (X × Bool)

def send {X : Type} : Key X → Sample X
  | none => ∅
  | some z => {z}

/-- The compression predicate used by SampleCompression.ConflictListColoring.
The output need not be a member of H. -/
def Comp {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X) (dec : Sample X → X → Bool),
    ∀ S, (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
      enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b

section General
variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (val : V → X → Bool)

def obs (v : V) (D : Finset X) : Sample X := D.image fun i => (i,val v i)

omit [Fintype X] [Fintype V] in
@[simp] theorem mem_obs (v : V) (D : Finset X) (i : X) (b : Bool) :
    (i,b) ∈ obs val v D ↔ i ∈ D ∧ val v i = b := by simp [obs]

/-- Only the full and the single-erasure samples are assumed decodable. -/
def LocalCover (dec : Key X → X → Bool) : Prop :=
  ∀ v : V, ∀ D : Finset X, (D = univ ∨ ∃ i, D = univ.erase i) →
    ∃ m : Key X, send m ⊆ obs val v D ∧ ∀ i ∈ D, dec m i = val v i

omit [Fintype V] in
theorem local_of_comp (hc : Comp (Set.range val) 1) :
    ∃ dec, LocalCover val dec := by
  obtain ⟨enc, dec, h⟩ := hc
  refine ⟨dec ∘ send, ?_⟩
  intro v D _
  obtain ⟨sub, small, good⟩ := h (obs val v D)
    ⟨val v, ⟨v,rfl⟩, fun i b hi => ((mem_obs ..).mp hi).2⟩
  have repr : ∃ m, send m = enc (obs val v D) := by
    rcases Nat.eq_zero_or_pos (enc (obs val v D)).card with hz|hp
    · exact ⟨none, (card_eq_zero.mp hz).symm⟩
    · obtain ⟨z,hz⟩ := card_eq_one.mp (show (enc (obs val v D)).card = 1 by omega)
      exact ⟨some z, hz.symm⟩
  obtain ⟨m, hm⟩ := repr
  refine ⟨m, hm.symm ▸ sub, ?_⟩
  intro i hi
  simp only [Function.comp_apply, hm]
  exact good _ _ ((mem_obs ..).mpr ⟨hi,rfl⟩)

abbrev Edge (x y : V) (i : X) := x ≠ y ∧ ∀ j, j ≠ i → val x j = val y j

/-- Each literal has one source; different axes have distinct sources.
An arrow must have a neighbour that is not the source of the opposite literal. -/
structure Arrows where
  src : X → Bool → V
  separate : ∀ i j, i ≠ j → ∀ b c, src i b ≠ src j c
  points : ∀ i b, val (src i b) i = b ∧ ∃ y, Edge val (src i b) y i ∧ src i (!b) ≠ y

theorem arrows_of_local (hinj : Function.Injective val)
    (hsat : Fintype.card V = Fintype.card (Key X))
    {dec : Key X → X → Bool} (hc : LocalCover val dec) : Nonempty (Arrows val) := by
  have full (v : V) : ∃ m, dec m = val v := by
    obtain ⟨m, _, good⟩ := hc v univ (Or.inl rfl)
    exact ⟨m, funext (fun i => good i (mem_univ _))⟩
  choose enc henc using full
  have inj : Function.Injective enc := by
    intro v w e
    apply hinj
    rw [← henc, ← henc, e]
  have bij := (Fintype.bijective_iff_injective_and_card enc).mpr ⟨inj,hsat⟩
  choose inv hinv using bij.surjective
  have hdec (m : Key X) : dec m = val (inv m) := by
    simpa only [hinv] using henc (inv m)
  have dinj : Function.Injective dec := by
    intro a b e
    rw [hdec, hdec] at e
    simpa only [hinv] using congrArg enc (hinj e)
  refine ⟨fun i b => inv (some (i,b)), ?_, ?_⟩
  · intro i j h b c eq
    have ee := congrArg enc eq
    simp only [hinv, Option.some.injEq, Prod.mk.injEq] at ee
    exact h ee.1
  · intro i b
    let x := inv (some (i,b))
    have de : dec (some (i,b)) = val x := hdec _
    obtain ⟨a, sa, ga⟩ := hc x univ (Or.inl rfl)
    have ae : a = some (i,b) := dinj ((funext fun j => ga j (mem_univ j)).trans de.symm)
    subst a
    refine ⟨((mem_obs ..).mp (sa (mem_singleton_self (i,b)))).2, ?_⟩
    obtain ⟨m, sm, gm⟩ := hc x (univ.erase i) (Or.inr ⟨i,rfl⟩)
    have ban (c : Bool) : inv (some (i,c)) ≠ inv m := by
      intro eq
      have ee : some (i,c) = m := by simpa only [hinv] using congrArg enc eq
      rw [← ee] at sm
      exact notMem_erase i univ (((mem_obs ..).mp (sm (mem_singleton_self (i,c)))).1)
    refine ⟨inv m, ⟨ban b, ?_⟩, ban (!b)⟩
    intro j hj
    rw [← hdec m]
    exact (gm j (mem_erase.mpr ⟨hj,mem_univ _⟩)).symm

end General

inductive Axis | a | b | c | d deriving DecidableEq, Repr
inductive Word | A | B | U | V | P | Q | R | S | T deriving DecidableEq, Repr
open Axis Word

instance : Fintype Axis := ⟨{a,b,c,d}, by intro i; cases i <;> simp⟩
instance : Fintype Word := ⟨{A,B,U,V,P,Q,R,S,T}, by intro i; cases i <;> simp⟩

def bits (i j k l : Bool) : Axis → Bool
  | a => i
  | b => j
  | c => k
  | d => l

def bit : Word → Axis → Bool
  | A => bits false false false false -- 0000
  | B => bits true  false true  true  -- 1011
  | U => bits false false true  false -- 0010
  | V => bits true  false false true  -- 1001
  | P => bits false false false true  -- 0001
  | Q => bits true  false true  false -- 1010
  | R => bits false true  false false -- 0100
  | S => bits false true  true  true  -- 0111
  | T => bits true  true  true  true  -- 1111

def H : Set (Axis → Bool) := Set.range bit

/-- With two disjoint edges and opposite centre labels the orientation is synchronized. -/
theorem sync {Y : Type} {x y left right u v : Y}
    (h0 : (x = left ∧ y ≠ u) ∨ (x = v ∧ y ≠ right))
    (h1 : (y = right ∧ x ≠ v) ∨ (y = u ∧ x ≠ left))
    (block : x ≠ left ∨ y ≠ right) : x = v ∧ y = u := by
  grind

set_option maxHeartbeats 1000000 in
theorem noArrows (p : Arrows bit) : False := by
  have restrictB : ∀ x y, bit x b = false → Edge bit x y b → x = A ∨ x = B := by decide
  have block (i : Axis) (hi : i ≠ b) : p.src i false ≠ A ∨ p.src i true ≠ B := by
    obtain ⟨hx, y, he, _⟩ := p.points b false
    rcases restrictB _ _ hx he with h|h
    · exact Or.inl (h ▸ p.separate i b hi false false)
    · exact Or.inr (h ▸ p.separate i b hi true false)
  have forced (i : Axis) (hi : i ≠ b) (u v : Word)
      (h0 : ∀ x y, bit x i = false → Edge bit x y i →
        (x = A ∧ y = u) ∨ (x = v ∧ y = B))
      (h1 : ∀ x y, bit x i = true → Edge bit x y i →
        (x = B ∧ y = v) ∨ (x = u ∧ y = A)) :
      p.src i false = v ∧ p.src i true = u := by
    obtain ⟨h, y, he, hn⟩ := p.points i false
    obtain ⟨h', y', he', hn'⟩ := p.points i true
    apply sync _ _ (block i hi)
    · rcases h0 _ _ h he with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact Or.inl ⟨x,hn⟩
      · exact Or.inr ⟨x,hn⟩
    · rcases h1 _ _ h' he' with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact Or.inl ⟨x,hn'⟩
      · exact Or.inr ⟨x,hn'⟩
  obtain ⟨fV,fU⟩ := forced c (by decide) U V (by decide) (by decide)
  obtain ⟨fQ,fP⟩ := forced d (by decide) P Q (by decide) (by decide)
  have restrictA : ∀ x y, bit x a = false → Edge bit x y a →
      x = U ∨ x = P ∨ (x = S ∧ y = T) := by decide
  have restrictA' : ∀ x y, bit x a = true → Edge bit x y a →
      x = V ∨ x = Q ∨ x = T := by decide
  obtain ⟨ha, y, he, hn⟩ := p.points a false
  obtain ⟨ha', y', he', _⟩ := p.points a true
  have nU := p.separate a c (by decide) false true
  have nP := p.separate a d (by decide) false true
  have nV := p.separate a c (by decide) true false
  have nQ := p.separate a d (by decide) true false
  change p.src a true ≠ y at hn
  have allow := restrictA _ _ ha he
  have allow' := restrictA' _ _ ha' he'
  grind

theorem impossible_local (dec : Key Axis → Axis → Bool) : ¬ LocalCover bit dec := by
  intro hc
  have inj : Function.Injective bit := by
    have h : ∀ x y, (∀ i, bit x i = bit y i) → x = y := by decide
    exact fun x y e => h x y (congrFun e)
  have sat : Fintype.card Word = Fintype.card (Key Axis) := by decide
  obtain ⟨p⟩ := arrows_of_local bit inj sat hc
  exact noArrows p

theorem no_comp : ¬ Comp H 1 := by
  intro hc
  obtain ⟨dec,h⟩ := local_of_comp bit hc
  exact impossible_local dec h

#print axioms arrows_of_local
#print axioms no_comp
end DeskSeparation
