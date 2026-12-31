/-
SPDX-License-Identifier: Apache-2.0
Shattered pairs and the obstruction to shattering triples.
Developed with OpenAI Codex.
-/
import Lift

open PI8AProofPI8Reduction

namespace DeskLift
variable {X : Type}

def Missing (H : Set (F X)) (i j k : X) : Prop :=
  ∃ p q r : Bool, ∀ h ∈ H, h i ≠ p ∨ h j ≠ q ∨ h k ≠ r

/-- VC dimension two: some pair realizes all four patterns, no triple
realizes all eight. The triple condition may include repeated coordinates. -/
def VCtwo (H : Set (F X)) : Prop :=
  (∃ i j, i ≠ j ∧ ∀ p q : Bool, ∃ h ∈ H, h i = p ∧ h j = q) ∧
  ∀ i j k, Missing H i j k

theorem preserve_vc {H : Set (F X)} {a b : F X}
    (ha : a ∈ H) (hb : b ∈ H) (hv : VCtwo H) : VCtwo (expand H a b) := by
  have up (i j : Option X) : Missing (expand H a b) none i j := by
    refine ⟨true,!(ext true a i),!(ext true b j),?_⟩
    rintro g (rfl|rfl|⟨v,_,rfl⟩)
    · exact Or.inr (Or.inl (by cases ext true a i <;> decide))
    · exact Or.inr (Or.inr (by cases ext true b j <;> decide))
    · exact Or.inl Bool.false_ne_true
  constructor
  · obtain ⟨i,j,ne,hij⟩ := hv.1
    refine ⟨some i,some j,fun e => ne (Option.some.inj e),?_⟩
    intro p q
    obtain ⟨g,hg,f⟩ := hij p q
    exact ⟨ext false g,Or.inr (Or.inr ⟨g,hg,rfl⟩),f⟩
  · rintro (_|i) j k
    · exact up j k
    cases j with
    | none =>
      obtain ⟨p,q,r,h⟩ := up (some i) k
      refine ⟨q,p,r,?_⟩
      intro g hg
      rcases h g hg with e|e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    | some j =>
      cases k with
      | none =>
        obtain ⟨p,q,r,h⟩ := up (some i) (some j)
        refine ⟨q,r,p,?_⟩
        intro g hg
        rcases h g hg with e|e|e
        · exact Or.inr (Or.inr e)
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      | some k =>
        obtain ⟨p,q,r,h⟩ := hv.2 i j k
        refine ⟨p,q,r,?_⟩
        rintro g (rfl|rfl|⟨v,hv',rfl⟩)
        · exact h a ha
        · exact h b hb
        · exact h v hv'

open DeskSeparation Axis
set_option maxHeartbeats 1000000 in
theorem base_vc : VCtwo H := by
  constructor
  · have good : ∀ p q : Bool, ∃ v, bit v a = p ∧ bit v b = q := by decide
    refine ⟨a,b,by decide,?_⟩
    intro p q
    obtain ⟨v,h⟩ := good p q
    exact ⟨bit v,⟨v,rfl⟩,h⟩
  · have gap : ∀ i j k : Axis, ∃ p q r : Bool, ∀ v,
        bit v i ≠ p ∨ bit v j ≠ q ∨ bit v k ≠ r := by decide +kernel
    intro i j k
    obtain ⟨p,q,r,h⟩ := gap i j k
    refine ⟨p,q,r,?_⟩
    rintro _ ⟨v,rfl⟩
    exact h v

end DeskLift
