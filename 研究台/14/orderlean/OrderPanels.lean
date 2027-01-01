/-
SPDX-License-Identifier: Apache-2.0
Rational single-field tables, arbitrary winning events and axis separation.
Developed with OpenAI Codex.
-/
import OrderProjection

namespace OrderRigidity
noncomputable section
open Finset
open scoped Classical
variable {Ω L I V : Type*} [Fintype Ω] [Fintype L]

/-- A comparison (or any event) is read from a single field.
No rationality of the full cell law is required. -/
def Reads (z : Ω → V) (p : Ω → Prop) : Prop :=
  ∀ i j, z i = z j → (p i ↔ p j)

omit [Fintype Ω] in
theorem Reads.inter {z : Ω → V} {p q : Ω → Prop}
    (hp : Reads z p) (hq : Reads z q) : Reads z (fun i => p i ∧ q i) :=
  fun i j e => and_congr (hp i j e) (hq i j e)

def RationalPanel (A : Table Ω L) (z : Ω → V) : Prop :=
  ∀ v a, Q (A.joint (fun i => z i = v) a)

namespace Table
variable (A : Table Ω L)

/-- Exact marginal conservation after a deterministic compression.
Only a finite set of actually observed report values is needed. -/
theorem joint_pull {z : Ω → V} {p : Ω → Prop} (read : Reads z p) (d : L) :
    A.joint p d =
      ∑ v ∈ (univ.filter p).image z, A.joint (fun i => z i = v) d := by
  let T := (univ.filter p).image z
  have member (i : Ω) : z i ∈ T ↔ p i := by
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      exact (read j i e).mp (mem_filter.mp hj).2
    · exact fun h => mem_image_of_mem z (mem_filter.mpr ⟨mem_univ i,h⟩)
  unfold joint
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  by_cases h : p i
  · rw [ite_eq_left h, ite_eq_left ((member i).mpr h)]
  · rw [ite_eq_right h, ite_eq_right ((member i).not.mpr h)]

theorem joint_split {a b : L} (ne : a ≠ b) (d : L) :
    A.joint (A.edge a b) d + A.joint (A.edge b a) d = ∑ i, A.mass i * A.post i d := by
  unfold joint edge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [A.flip i _ _ ne]
  by_cases h : A.beats i b a <;> simp [h]

end Table

theorem RationalPanel.compress {A : Table Ω L} {z : Ω → V} {p : Ω → Prop}
    (panel : RationalPanel A z) (read : Reads z p) (d : L) : Q (A.joint p d) := by
  rw [A.joint_pull read d]
  exact Q.sum (fun v _ => panel v d)

/-- Fields may have different alphabets and may be arbitrarily dependent. -/
structure Reports (A : Table Ω L) (I : Type*) (V : I → Type*) where
  read : (i : I) → Ω → V i
  rational : ∀ i, RationalPanel A (read i)
  byAxis : L → L → I
  localRule : ∀ a b, a ≠ b → Reads (read (byAxis a b)) (A.edge a b)

theorem Reports.compress {A : Table Ω L} {V' : I → Type*} (D : Reports A I V') :
    RationalEdges A :=
  fun a b ne => (D.rational _).compress (D.localRule a b ne)

namespace Ranked
variable {A : Table Ω L} {w : Profile} {a b c : L}
variable (h : Ranked A w)
include h

/-- Joint masses for (a>b, X); multiply by two for the conditional law. -/
theorem joint_edge (rat : RationalEdges A) (d : Three a b c) :
    A.joint (A.edge a b) a = (2-w.budget)/6 ∧
    A.joint (A.edge a b) b = w.budget/6 ∧
    A.joint (A.edge a b) c = 1/6 := by
  have x : A.joint (A.edge a b) a = (2-w.budget)/6 := by
    rw [h.winner d.rotate.rotate, h.balanced rat d, h.uniform rat d.rotate.rotate]
    unfold Profile.budget
    linarith only [w.total]
  have y : A.joint (A.edge a b) b = w.budget/6 := by
    rw [h.loser d,h.balanced rat d,h.uniform rat d]
    unfold Profile.budget
    ring
  refine ⟨x,y,?_⟩
  have total : ∑ u, A.joint (A.edge a b) u = 1/2 :=
    (A.sum_joint _).trans (h.balanced rat d)
  rw [d.sum A.size,x,y] at total
  linarith only [total]

theorem prior (rat : RationalEdges A) (d : Three a b c) :
    ∑ i, A.mass i * A.post i a = 1/3 := by
  rw [← A.joint_split d.ab, (h.joint_edge rat d).1, (h.joint_edge rat d.swap).2.1]
  ring

/-- If a single rational field revealed both comparisons, it would also
reveal their conjunction. The conjunction has mass 1/6 but contains an
irrational joint mass for its middle label. -/
theorem no_shared (rat : RationalEdges A) (d : Three a b c)
    {z : Ω → V} (panel : RationalPanel A z)
    (ab : Reads z (A.edge a b)) (bc : Reads z (A.edge b c)) : False := by
  have q : Q (A.joint (A.order a b c) b) := panel.compress (ab.inter bc) b
  rw [(h.joint_order rat d).2.1] at q
  apply w.midIrr
  obtain ⟨u,hu⟩ := q
  refine ⟨u*6,?_⟩
  push_cast
  rw [hu]
  ring

theorem axes {V' : I → Type*} (D : Reports A I V') (d : Three a b c) :
    Three (D.byAxis a b) (D.byAxis b c) (D.byAxis c a) := by
  have diff {u v t : L} (s : Three u v t) : D.byAxis u v ≠ D.byAxis v t := by
    intro eq
    have first := D.localRule u v s.ab
    rw [eq] at first
    exact h.no_shared D.compress s (D.rational _) first (D.localRule _ _ s.bc)
  exact ⟨diff d,(diff d.rotate.rotate).symm,diff d.rotate⟩

theorem three_required [Fintype I] {V' : I → Type*}
    (D : Reports A I V') (d : Three a b c) : 3 ≤ Fintype.card I := by
  have ne := h.axes D d
  have n := card_le_univ ({D.byAxis a b,D.byAxis b c,D.byAxis c a} : Finset I)
  simpa [ne.ab,ne.ac,ne.bc] using n

end Ranked
end
end OrderRigidity
