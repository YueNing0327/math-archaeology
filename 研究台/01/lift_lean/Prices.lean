/-
SPDX-License-Identifier: Apache-2.0
Half-integrality and the impossibility of an empty-message-only distribution.
Developed with OpenAI Codex.
-/
import Transport
import Fractional

open Finset PI8AProofPI8Reduction
open scoped Classical
namespace DeskLift
noncomputable section
variable {X : Type}

def Half (w : Tab X) : Prop :=
  ∀ m g, w m g = 0 ∨ w m g = (1:ℝ)/2 ∨ w m g = 1

theorem half_preserved {w : Tab X} (hw : Half w) (M : Y X) (b : F X) :
    Half (transport w M b) := by
  intro m g
  unfold transport
  split
  · unfold point; split <;> simp
  · split <;> unfold raiseRow <;> split <;> first | apply hw | exact Or.inl rfl

theorem base_half : Half DeskSeparation.frac := by
  intro m g
  unfold DeskSeparation.frac
  split_ifs <;> norm_num

variable [Fintype X]

/-- If the empty message alone suffices even fractionally, every
complete realization must take at least one unit from its single row. -/
theorem zero_mass {H : Set (F X)} {w : Tab X} (hw : W H 0 w)
    {g : F X} (hg : g ∈ H) : 1 ≤ w ∅ g := by
  let s := (univ : Finset X).image fun i => (i,g i)
  have fit : fits s g := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rfl
  have he : available (cap 0) s = {∅} := by
    ext m
    simp [cap]
    rintro rfl
    exact empty_subset _
  have h := (feasible_cap.mpr hw).2.2 s ⟨g,hg,fit⟩
  rw [he,sum_singleton,mass,sum_eq_single g] at h
  · rwa [ite_eq_left fit] at h
  · intro v _ ne
    apply ite_eq_right
    intro vf
    exact ne (funext fun i => vf (i,g i) (mem_image_of_mem _ (mem_univ i)))
  · intro hn
    exact (hn (mem_univ _)).elim

theorem fractional_min {H : Set (F X)} {a b : F X} (ha : a ∈ H) (hb : b ∈ H)
    (ne : a ≠ b) (feasible : ∃ w, W H 1 w) :
    IsLeast {k : ℕ | ∃ w, W H k w} 1 := by
  refine ⟨feasible,?_⟩
  rintro (_|k) ⟨w,hw⟩
  · have le := sum_le_sum_of_subset_of_nonneg (f:=w ∅)
      (subset_univ ({a,b} : Finset (F X))) (fun v _ _ => hw.1 ∅ v)
    rw [sum_pair ne,hw.2.1] at le
    linarith only [le,zero_mass hw ha,zero_mass hw hb]
  · exact Nat.succ_pos _

end
end DeskLift
