/-
SPDX-License-Identifier: Apache-2.0
Extending any anchored decoder, with its exceptional messages unchanged.
Developed with OpenAI Codex.
-/
import Lift

open Finset
open scoped Classical
open PI8AProofPI8Reduction
open DeskSeparation (Comp)

namespace DeskLift
noncomputable section
variable {X : Type}

abbrev Decoder (X : Type) := Y X → F X

def Wins (H : Set (F X)) (A : Menu X) (d : Decoder X) : Prop :=
  ∀ s, realS H s → ∃ m ∈ available A s, fits s (d m)

def carry (d : Decoder X) (M : Y X) (b : F X) : Decoder (Option X) := fun t =>
  if t = fresh true then ext true b
  else if t = fresh false then ext false (d M)
  else ext (mark M (pull t)) (d (pull t))

theorem carry_route (d : Decoder X) (M : Y X) (b : F X) (m : Y X) (s : Y (Option X)) :
    carry d M b (route M s m) = ext (moved M s m) (d m) := by
  by_cases h : m = M
  · subst m
    by_cases z : (none,false) ∈ s
    · simp [carry,route,z,fresh_ne.symm,moved]
    · simp [carry,route,z,moved]
  · simp [carry,route,h,moved,mark]

theorem carry_fixed {d : Decoder X} {M : Y X} {b a : F X} (da : d M = a) :
    carry d M b (old M) = ext true a := by simp [carry,mark,da]

theorem carry_menu {H : Set (F X)} {a b : F X} {j : X}
    {A : Menu X} {B : Menu (Option X)} {d : Decoder X}
    (ab : Extends A B) (ha : a ∈ H) (hb : b ∈ H)
    (agree : ∀ i, i ≠ j → a i = b i)
    (am : A (anchor a j)) (hw : Wins H A d) (da : d (anchor a j) = a) :
    Wins (expand H a b) B (carry d (anchor a j) b) := by
  intro s hs
  by_cases one : (none,true) ∈ s
  · rcases upper agree hs one with h|⟨sub,h⟩
    · exact ⟨fresh true,mem_avail.mpr ⟨singleton_subset_iff.mpr one,ab.add true⟩,by
        simpa [carry] using h⟩
    · refine ⟨old (anchor a j),mem_avail.mpr ⟨sub,ab.keep _ am⟩,?_⟩
      rwa [carry_fixed da]
  · obtain ⟨m,hm,hf⟩ := hw _ (pull_real ha hb hs)
    refine ⟨_,route_mem ab (anchor a j) hm,?_⟩
    rw [carry_route]
    exact moved_fits one hf

theorem comp_of_wins {H : Set (F X)} {A : Menu X} {d : Decoder X} {k : ℕ}
    (win : Wins H A d) (bound : ∀ m, A m → m.card ≤ k) : Comp H k := by
  have exists_m (s : Y X) : ∃ m, realS H s → m ∈ available A s ∧ fits s (d m) := by
    by_cases h : realS H s
    · obtain ⟨m,hm,hf⟩ := win s h
      exact ⟨m,fun _ => ⟨hm,hf⟩⟩
    · exact ⟨∅,fun r => (h r).elim⟩
  choose enc he using exists_m
  refine ⟨enc,d,?_⟩
  rintro s ⟨v,hv,hf⟩
  obtain ⟨hm,hit⟩ := he s ⟨v,hv,by rintro ⟨i,b⟩ hi; exact hf i b hi⟩
  obtain ⟨hs,am⟩ := mem_avail.mp hm
  exact ⟨hs,bound _ am,fun i b => hit (i,b)⟩

def extra (e : Y X) : Menu X := fun m => m.card ≤ 1 ∨ m = e

theorem extra_extends (e : Y X) : Extends (extra e) (extra (old e)) where
  keep := by
    intro m hm
    rcases hm with h|h
    · exact Or.inl (by rwa [card_old])
    · exact Or.inr (congrArg old h)
  add := by intro c; exact Or.inl (by simp [fresh])

theorem comp_two {H : Set (F X)} {e : Y X} {d : Decoder X}
    (he : e.card = 2) (win : Wins H (extra e) d) : Comp H 2 :=
  comp_of_wins win (by
    intro m hm
    rcases hm with h|rfl
    · exact h.trans (by decide)
    · exact he.le)

end
end DeskLift
