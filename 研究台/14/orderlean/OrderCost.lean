/-
SPDX-License-Identifier: Apache-2.0
Single-panel binary decisions and conservation of the total budget
under arbitrary couplings. Developed with OpenAI Codex.
-/
import OrderEntropy
import OrderPanels

namespace OrderRigidity
noncomputable section
open Finset
open scoped Classical

variable {Ω L I V : Type*} [Fintype Ω] [Fintype L]

namespace Table
variable (A : Table Ω L)

def pairCost (a b : L) : ℝ :=
  A.joint (A.edge a b) b + A.joint (A.edge b a) a

theorem expected_triple {a b c : L} (d : Three a b c) :
    A.expected = A.pairCost a b + A.pairCost b c + A.pairCost c a := by
  unfold expected pairCost joint
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold meanLoss edge
  rw [d.sum A.size,A.loss_triple i d.swap,A.loss_triple i d,A.loss_triple i d.switch]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, mul_ite, mul_zero, mul_one]
  ring

def panel (z : Ω → V) (v : V) (d : L) := A.joint (fun i => z i = v) d

def bestOn (z : Ω → V) (a b : L) : Prop :=
  ∀ i, (A.beats i a b → A.panel z (z i) b ≤ A.panel z (z i) a) ∧
       (A.beats i b a → A.panel z (z i) a ≤ A.panel z (z i) b)

variable [Fintype V]

def duel (z : Ω → V) (a b : L) := ∑ v, min (A.panel z v a) (A.panel z v b)

theorem edge_sum {z : Ω → V} {a b : L}
    (read : Reads z (A.edge a b)) (d : L) :
    A.joint (A.edge a b) d =
      ∑ v, if (∃ i, z i = v ∧ A.beats i a b) then A.panel z v d else 0 := by
  rw [A.joint_pull read,← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp only [mem_image,mem_filter,mem_univ,true_and,edge]
  exact exists_congr fun _ => and_comm

theorem cost_duel {z : Ω → V} {a b : L} (ne : a ≠ b)
    (read : Reads z (A.edge a b)) (localBest : A.bestOn z a b) :
    A.pairCost a b = A.duel z a b := by
  have rev : Reads z (A.edge b a) := by
    intro i j e
    unfold edge
    rw [A.flip i b a ne.symm,A.flip j b a ne.symm]
    exact not_congr (read i j e)
  unfold pairCost duel
  rw [A.edge_sum read,A.edge_sum rev,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v _
  by_cases avail : ∃ i, z i = v
  · obtain ⟨i,rfl⟩ := avail
    have eq (u t : L) (rule : Reads z (A.edge u t)) :
        (∃ j, z j = z i ∧ A.beats j u t) ↔ A.beats i u t := by
      constructor
      · rintro ⟨j,e,h⟩
        exact (rule j i e).mp h
      · exact fun h => ⟨i,rfl,h⟩
    by_cases h : A.beats i a b
    · rw [ite_eq_left ((eq a b read).mpr h),
          ite_eq_right ((eq b a rev).not.mpr ((A.flip i a b ne).mp h)),
          add_zero,min_eq_right ((localBest i).1 h)]
    · have h' := (A.flip i b a ne.symm).mpr h
      rw [ite_eq_right ((eq a b read).not.mpr h),ite_eq_left ((eq b a rev).mpr h'),
          zero_add,min_eq_left ((localBest i).2 h')]
  · have none (x y : L) : ¬ ∃ i, z i = v ∧ A.beats i x y :=
      fun ⟨i,e,_⟩ => avail ⟨i,e⟩
    have zero (x : L) : A.panel z v x = 0 :=
      sum_eq_zero fun i _ => ite_eq_right (fun e => avail ⟨i,e⟩)
    rw [ite_eq_right (none a b),ite_eq_right (none b a),zero a,zero b,min_self,add_zero]

end Table

namespace Reports
variable {A : Table Ω L} {Fields : I → Type*} [∀ j, Fintype (Fields j)]

/-- Ties are unrestricted; the selected comparison on a field must
choose a no-worse answer, and the field's binary error must be minimal. -/
structure Optimal (D : Reports A I Fields) : Prop where
  vote : ∀ a b, a ≠ b → A.bestOn (D.read (D.byAxis a b)) a b
  axis : ∀ a b, a ≠ b → ∀ j, A.duel (D.read (D.byAxis a b)) a b ≤ A.duel (D.read j) a b

def tab (D : Reports A I Fields) (j : I) : Fields j → L → ℝ := A.panel (D.read j)
def risk (D : Reports A I Fields) (j : I) (a b : L) := A.duel (D.read j) a b

theorem Optimal.realizes {D : Reports A I Fields} (h : D.Optimal)
    {a b : L} (ne : a ≠ b) : IsLeast (Set.range (fun j => D.risk j a b)) (A.pairCost a b) := by
  rw [A.cost_duel ne (D.localRule _ _ ne) (h.vote _ _ ne)]
  refine ⟨⟨D.byAxis a b,rfl⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact h.axis a b ne j

/-- If a,b,c are three distinct labels and e₁,e₂,e₃ are their binary
error minima, then their sum is exactly the expected number of losses. -/
theorem Optimal.cost {D : Reports A I Fields} (h : D.Optimal)
    {a b c : L} (d : Three a b c) {x y z : ℝ}
    (ab : IsLeast (Set.range (fun j => D.risk j a b)) x)
    (bc : IsLeast (Set.range (fun j => D.risk j b c)) y)
    (ca : IsLeast (Set.range (fun j => D.risk j c a)) z) :
    A.expected = x+y+z := by
  rw [A.expected_triple d,(h.realizes d.ab).unique ab,
    (h.realizes d.bc).unique bc,(h.realizes d.ac.symm).unique ca]

theorem Optimal.conserved {Ω' : Type*} [Fintype Ω'] {B : Table Ω' L}
    {D : Reports A I Fields} {E : Reports B I Fields}
    (h : D.Optimal) (k : E.Optimal) (same : D.tab = E.tab) :
    A.expected = B.expected := by
  have costs (a b : L) (j : I) : D.risk j a b = E.risk j a b := by
    change (∑ v, min (D.tab j v a) (D.tab j v b)) =
      ∑ v, min (E.tab j v a) (E.tab j v b)
    rw [same]
  have pair {a b : L} (ne : a ≠ b) : A.pairCost a b = B.pairCost a b := by
    have eq := funext (costs a b)
    have low := h.realizes ne
    rw [eq] at low
    exact low.unique (k.realizes ne)
  obtain ⟨a,b,c,d⟩ := A.labels
  rw [A.expected_triple d,B.expected_triple d,pair d.ab,pair d.bc,pair d.ac.symm]

end Reports
end
end OrderRigidity
