/-
SPDX-License-Identifier: Apache-2.0
Anchored extension of fractional and deterministic sample compression.
Developed with OpenAI Codex.
-/
import Conjectures.SampleCompression.MaximumFeasibleTableSupport
import Obstruction

open Finset
open scoped Classical
open PI8AProofPI8Reduction
open DeskSeparation (Comp)

namespace DeskLift
noncomputable section

variable {X : Type}

def ext (c : Bool) (u : F X) : F (Option X)
  | none => c
  | some i => u i

def rest (u : F (Option X)) : F X := fun i => u (some i)

@[simp] theorem rest_ext (c : Bool) (u : F X) : rest (ext c u) = u := rfl
@[simp] theorem ext_some (c : Bool) (u : F X) (i : X) : ext c u (some i) = u i := rfl
@[simp] theorem ext_none (c : Bool) (u : F X) : ext c u none = c := rfl

theorem ext_inj (c : Bool) : Function.Injective (ext (X:=X) c) := by
  intro x y e
  exact congrArg rest e

def cube : (Bool × F X) ≃ F (Option X) where
  toFun z := ext z.1 z.2
  invFun g := (g none, rest g)
  left_inv := by intro z; rfl
  right_inv := by intro g; funext i; cases i <;> rfl

def tag : X × Bool ↪ Option X × Bool where
  toFun z := (some z.1,z.2)
  inj' := by rintro ⟨i,x⟩ ⟨j,y⟩ e; simpa using e

def old (s : Y X) : Y (Option X) := s.map tag
def pull (s : Y (Option X)) : Y X := s.preimage tag (tag.injective.injOn)

@[simp] theorem pull_old (s : Y X) : pull (old s) = s := preimage_map tag s
@[simp] theorem mem_pull (s : Y (Option X)) (i : X) (b : Bool) :
    (i,b) ∈ pull s ↔ (some i,b) ∈ s := mem_preimage

@[simp] theorem mem_old (s : Y X) (i : X) (b : Bool) :
    (some i,b) ∈ old s ↔ (i,b) ∈ s := by
  rw [← mem_pull, pull_old]

@[simp] theorem none_old (s : Y X) (c : Bool) : (none,c) ∉ old s := by
  intro h
  obtain ⟨z,_,e⟩ := mem_map.mp h
  have h' : some z.1 = none := congrArg Prod.fst e
  cases h'

@[simp] theorem card_old (s : Y X) : (old s).card = s.card := card_map tag

theorem old_iff {s : Y X} {t : Y (Option X)} : old s ⊆ t ↔ s ⊆ pull t := by
  constructor
  · intro h z hz
    exact mem_preimage.mpr (h (mem_map.mpr ⟨z,hz,rfl⟩))
  · intro h z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact mem_preimage.mp (h hy)

theorem old_inj : Function.Injective (old (X:=X)) := by
  intro a b e
  simpa only [pull_old] using congrArg pull e

def expand (H : Set (F X)) (a b : F X) : Set (F (Option X)) :=
  insert (ext true a) (insert (ext true b) (ext false '' H))

theorem expand_card [Fintype X] {H : Set (F X)} {a b : F X} (ne : a ≠ b) :
    (expand H a b).ncard = H.ncard + 2 := by
  have fresh (x : F X) : ext true x ∉ ext false '' H := by
    rintro ⟨y,_,h⟩
    exact Bool.false_ne_true (congrFun h none)
  have fa : ext true a ∉ insert (ext true b) (ext false '' H) := by
    rintro (h|h)
    · exact ne (ext_inj true h)
    · exact fresh a h
  unfold expand
  rw [Set.ncard_insert_of_notMem fa, Set.ncard_insert_of_notMem (fresh b),
      Set.ncard_image_of_injective _ (ext_inj false)]

theorem pull_fits {s : Y (Option X)} {u : F (Option X)} (h : fits s u) :
    fits (pull s) (rest u) := by
  intro z hz
  exact h (tag z) (mem_preimage.mp hz)

theorem ext_fits {s : Y (Option X)} {u : F X} {c : Bool}
    (h : fits (pull s) u) (hnew : ∀ d, (none,d) ∈ s → c = d) : fits s (ext c u) := by
  rintro ⟨_|i,d⟩ hd
  · exact hnew d hd
  · exact h (i,d) ((mem_pull ..).mpr hd)

theorem pull_real {s : Y (Option X)} {H : Set (F X)} {a b : F X}
    (ha : a ∈ H) (hb : b ∈ H) (h : realS (expand H a b) s) : realS H (pull s) := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨rest g,?_,pull_fits hf⟩
  rcases hg with rfl|rfl|⟨u,hu,rfl⟩
  · exact ha
  · exact hb
  · exact hu

theorem old_real {s : Y X} {H : Set (F X)} (a b : F X)
    (h : realS H s) : realS (expand H a b) (old s) := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨ext false g, Or.inr (Or.inr ⟨g,hg,rfl⟩), ext_fits ?_ ?_⟩
  · rwa [pull_old]
  · simp

/-- The reverse direction does not require an anchor or saturation. -/
theorem restrict_comp {H : Set (F X)} {a b : F X} {k : ℕ}
    (h : Comp (expand H a b) k) : Comp H k := by
  obtain ⟨enc,dec,good⟩ := h
  refine ⟨fun s => pull (enc (old s)), fun m => rest (dec (old m)), ?_⟩
  intro s hr
  obtain ⟨v,hv,hf⟩ := old_real (H:=H) (s:=s) a b (by
    obtain ⟨v,hv,hf⟩ := hr
    exact ⟨v,hv,by rintro ⟨i,c⟩ h; exact hf i c h⟩)
  obtain ⟨hs,hk,hfit⟩ := good (old s) ⟨v,hv,fun i c => hf (i,c)⟩
  have eq : old (pull (enc (old s))) = enc (old s) := by
    refine Subset.antisymm (old_iff.mpr (Subset.refl _)) ?_
    rintro ⟨_|i,d⟩ hz
    · exact (none_old _ _ (hs hz)).elim
    · exact (mem_old ..).mpr ((mem_pull ..).mpr hz)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,d⟩ hz
    exact (mem_old ..).mp (hs ((mem_pull ..).mp hz))
  · rwa [← card_old, eq]
  · intro i d hi
    change rest (dec (old (pull (enc (old s))))) i = d
    rw [eq]
    exact hfit (some i) d ((mem_old ..).mpr hi)

/-- A message menu is a set of admissible retained literal sets.
The sample-dependent restriction m ⊆ s is imposed separately. -/
abbrev Menu (X : Type) := Y X → Prop
def cap (k : ℕ) : Menu X := fun m => m.card ≤ k
def available (A : Menu X) (s : Y X) : Finset (Y X) := s.powerset.filter A

@[simp] theorem mem_avail {A : Menu X} {s m : Y X} :
    m ∈ available A s ↔ m ⊆ s ∧ A m := by simp [available]

def anchor (a : F X) (j : X) : Y X := {(j,a j)}
def fresh (c : Bool) : Y (Option X) := {(none,c)}

@[simp] theorem old_anchor (a : F X) (j : X) : old (anchor a j) =
    anchor (ext true a) (some j) := by simp [anchor,old]; rfl

@[simp] theorem old_ne_fresh (s : Y X) (c : Bool) : old s ≠ fresh c := by
  intro h
  apply none_old s c
  rw [h]
  exact mem_singleton_self _

theorem fresh_ne : fresh (X:=X) true ≠ fresh false := by simp [fresh]

structure Extends (A : Menu X) (B : Menu (Option X)) : Prop where
  keep : ∀ m, A m → B (old m)
  add : ∀ c, B (fresh c)

theorem cap_extends {k : ℕ} (hk : 1 ≤ k) : Extends (cap (X:=X) k) (cap k) where
  keep := by simp [cap]
  add := by simpa [cap,fresh] using hk

/-- All available messages except the anchor are carried up unchanged.
If the sample specifies the new coordinate as zero, route the anchor
through the new zero literal instead. -/
def route (M : Y X) (s : Y (Option X)) (m : Y X) : Y (Option X) :=
  if m = M ∧ (none,false) ∈ s then fresh false else old m

theorem route_inj (M : Y X) (s : Y (Option X)) : Function.Injective (route M s) := by
  intro x y h
  unfold route at h
  split_ifs at h with hx hy hy
  · exact hx.1.trans hy.1.symm
  · exact (old_ne_fresh _ _ h.symm).elim
  · exact (old_ne_fresh _ _ h).elim
  · exact old_inj h

theorem route_mem {A : Menu X} {B : Menu (Option X)} (ab : Extends A B)
    (M : Y X) {s : Y (Option X)} {m : Y X} (hm : m ∈ available A (pull s)) :
    route M s m ∈ available B s := by
  obtain ⟨sub,am⟩ := mem_avail.mp hm
  unfold route
  split
  · rename_i h
    exact mem_avail.mpr ⟨singleton_subset_iff.mpr h.2, ab.add false⟩
  · exact mem_avail.mpr ⟨old_iff.mpr sub, ab.keep _ am⟩

def mark (M m : Y X) : Bool := if m = M then true else false
def moved (M : Y X) (s : Y (Option X)) (m : Y X) : Bool :=
  if (none,false) ∈ s then false else mark M m

theorem moved_fits {M m : Y X} {s : Y (Option X)} (ht : (none,true) ∉ s)
    {h : F X} (hh : fits (pull s) h) : fits s (ext (moved M s m) h) := by
  apply ext_fits hh
  intro d hd
  cases d
  · simp [moved,hd]
  · exact (ht hd).elim

/-- If the newly specified bit is one, either b fits, or the old anchor must
be visible and a fits. No other complete vectors occur in the upper face. -/
theorem upper {H : Set (F X)} {a b : F X} {j : X} {s : Y (Option X)}
    (agree : ∀ i, i ≠ j → a i = b i) (r : realS (expand H a b) s)
    (one : (none,true) ∈ s) :
    fits s (ext true b) ∨ (old (anchor a j) ⊆ s ∧ fits s (ext true a)) := by
  obtain ⟨u,hu,hf⟩ := r
  rcases hu with rfl | rfl | ⟨v,_,rfl⟩
  · by_cases h : (some j,a j) ∈ s
    · exact Or.inr ⟨old_iff.mpr (singleton_subset_iff.mpr ((mem_pull ..).mpr h)), hf⟩
    · left
      rintro ⟨_|i,c⟩ hc
      · exact hf _ hc
      · have e : a i = c := hf _ hc
        have ne : i ≠ j := by
          rintro rfl
          exact h (e.symm ▸ hc)
        exact (agree i ne).symm.trans e
  · exact Or.inl hf
  · exact (Bool.false_ne_true (hf _ one)).elim

end
end DeskLift
