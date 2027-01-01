/-
SPDX-License-Identifier: Apache-2.0
Real attainment with three binary fields and arbitrary labels.
Developed with OpenAI Codex.
-/
import OrderUniform

namespace OrderRigidity
open Finset
open scoped Classical
noncomputable section

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

/-- A field is indexed by the one label which does not participate.
Choosing either orientation of the other pair gives the same information. -/
theorem complement_pair {a b c x y : L} (size : Fintype.card L = 3)
    (d : Three a b c) (e : Three c x y) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have belongs (z : L) (hz : c ≠ z) : z = a ∨ z = b := by
    have mem : z ∈ ({a,b,c} : Finset L) := (d.exhaust size) ▸ mem_univ z
    simpa [hz.symm] using mem
  have h := e.bc
  rcases belongs x e.ab with rfl|rfl
  · exact Or.inl ⟨rfl,(belongs y e.ac).resolve_left h.symm⟩
  · exact Or.inr ⟨rfl,(belongs y e.ac).resolve_right h.symm⟩

theorem binary_fields {A : Table Ω L} (rat : RationalEdges A) :
    ∃ D : Reports A L (fun _ => Bool), ∀ c, ∃ x y,
      Three c x y ∧ ∀ i, D.read c i = true ↔ A.beats i x y := by
  choose x y pair using A.complete_label
  have third (a b : L) : ∃ c, a ≠ b → Three a b c := by
    by_cases ne : a ≠ b
    · obtain ⟨c,d⟩ := Uniform.third_label A.size ne
      exact ⟨c,fun _ => d⟩
    · exact ⟨a,fun h => (ne h).elim⟩
  choose axis haxis using third
  let z : L → Ω → Bool := fun c i => decide (A.beats i (x c) (y c))
  have report (c : L) (i : Ω) : z c i = true ↔ A.beats i (x c) (y c) := by simp [z]
  have rational (c : L) : RationalPanel A (z c) := by
    intro b a
    have ne := (pair c).bc
    cases b
    · have e : (fun i => z c i = false) = A.edge (y c) (x c) := by
        funext i
        apply propext
        unfold Table.edge
        rw [A.flip i _ _ ne.symm,← report c i]
        simp
      rw [e]
      exact rat _ _ ne.symm a
    · have e : (fun i => z c i = true) = A.edge (x c) (y c) :=
        funext (fun i => propext (report c i))
      rw [e]
      exact rat _ _ ne a
  have localRule (a b : L) (ne : a ≠ b) : Reads (z (axis a b)) (A.edge a b) := by
    let c := axis a b
    intro i j eq
    have seen : A.beats i (x c) (y c) ↔ A.beats j (x c) (y c) := by
      rw [← report,← report,show z c i = z c j from eq]
    unfold Table.edge
    rcases complement_pair A.size (haxis a b ne) (pair c) with ⟨u,v⟩|⟨u,v⟩
    · rwa [u,v] at seen
    · rw [u,v] at seen
      rw [A.flip i _ _ ne,A.flip j _ _ ne]
      exact not_congr seen
  exact ⟨⟨z,rational,axis,localRule⟩,fun c => ⟨x c,y c,pair c,report c⟩⟩

namespace Uniform
variable (size : Fintype.card L = 3) {w : Profile} (g : Geometric w)

/-- There is no unreported auxiliary information in the permutation cell:
the tuple of reports separates those cells. -/
theorem recovered (D : Reports (law size w g) L (fun _ => Bool)) :
    Function.Injective (fun e => fun j => D.read j e) := by
  intro e f eq
  have r : (law size w g).beats e = (law size w g).beats f := by
    funext a b
    apply propext
    by_cases ne : a ≠ b
    · exact D.localRule _ _ ne e f (congrFun eq _)
    have same : a = b := of_not_not ne
    subst b
    exact iff_of_false ((law size w g).irrefl e a) ((law size w g).irrefl f a)
  apply Equiv.ext
  intro a
  apply Fin.ext
  rw [← losses size g e a,← losses size g f a,Table.loss,Table.loss,r]

include size in
/-- Sharpness for every symbolic admissible budget. The fields are binary,
the three single-field tables are rational, and each bit is balanced. -/
theorem attain {m : ℝ} (u : Budget m) :
    ∃ (A : Table (L ≃ Fin 3) L) (D : Reports A L (fun _ => Bool)),
      Target D m ∧ A.conditionalEntropy = ideal m ∧
      Function.Injective (fun e => fun j => D.read j e) ∧
      (∀ c, A.prob (fun e => D.read c e = true) = 1/2) ∧
      (∀ a, (∑ i, A.mass i * A.post i a) = 1/3) := by
  let A := law size u.profile u.geometry
  have success : Achiever A u.profile := achieved size u.geometry
  obtain ⟨D,bits⟩ := binary_fields (A:=A) (rational size u.geometry)
  have dir := u.budget_eq.trans_lt u.lt_one
  have opt := success.optimal D u.geometry dir
  have cost : A.expected = m := success.cost.trans u.budget_eq
  have target : Target D m :=
    ⟨opt,opt.total_iff.mpr cost,u.pos,u.lt_one,u.nonsquare⟩
  refine ⟨A,D,target,success.equality,recovered size u.geometry D,?_,?_⟩
  · intro c
    obtain ⟨x,y,h,e⟩ := bits c
    exact (A.prob_ext e).trans (pair size u.geometry h.bc)
  · intro a
    obtain ⟨b,c,d⟩ := A.complete_label a
    exact (target.three_bits success.equality d).2.1

end Uniform
end
end OrderRigidity
