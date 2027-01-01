/-
SPDX-License-Identifier: Apache-2.0
Empirical §5: uniformity and uniqueness for any attaining coupling.
All input hypotheses in Target are single-panel or scalar budget conditions.
Developed with OpenAI Codex.
-/
import OrderForced

namespace OrderRigidity
noncomputable section
open Finset

def ideal (m : ℝ) :=
  -( (1-m+bottom m)*Real.log (1-m+bottom m) +
     (m-2*bottom m)*Real.log (m-2*bottom m) + bottom m*Real.log (bottom m))

variable {Ω Ω' L I I' : Type*} [Fintype Ω] [Fintype Ω'] [Fintype L]
variable {A : Table Ω L} {B : Table Ω' L} {Fields : I → Type*}
    {Fields' : I' → Type*} [∀ j, Fintype (Fields j)] [∀ j, Fintype (Fields' j)]
variable {D : Reports A I Fields} {E : Reports B I' Fields'} {m : ℝ}

/-- The budget m is specified by three binary minima on the observed panels,
rather than by the unobserved joint posteriors. -/
def Reports.Total (D : Reports A I Fields) (m : ℝ) : Prop :=
  ∃ (a b c : L) (x y z : ℝ), Three a b c ∧
    IsLeast (Set.range (fun j => D.risk j a b)) x ∧
    IsLeast (Set.range (fun j => D.risk j b c)) y ∧
    IsLeast (Set.range (fun j => D.risk j c a)) z ∧ x+y+z=m

theorem Reports.Optimal.total_iff (h : D.Optimal) : D.Total m ↔ A.expected = m := by
  constructor
  · rintro ⟨a,b,c,x,y,z,d,ab,bc,ca,rfl⟩
    exact h.cost d ab bc ca
  · intro eq
    obtain ⟨a,b,c,d⟩ := A.labels
    exact ⟨a,b,c,_,_,_,d,h.realizes d.ab,h.realizes d.bc,h.realizes d.ac.symm,
      (A.expected_triple d).symm.trans eq⟩

theorem RationalEdges.expected (h : RationalEdges A) : Q A.expected := by
  have q {a b : L} (d : a ≠ b) : Q (A.pairCost a b) := (h a b d b).add (h b a d.symm a)
  obtain ⟨a,b,c,d⟩ := A.labels
  rw [A.expected_triple d]
  exact ((q d.ab).add (q d.bc)).add (q d.ac.symm)

/-- No independent-fields assumption, uniform-prior assumption, tie-breaking
convention or rational-order assumption is included. Positive cells alone
are represented. The selected binary decisions realize their individual minima. -/
structure Target (D : Reports A I Fields) (m : ℝ) : Prop where
  optimal : D.Optimal
  total : D.Total m
  positive : 0 < m
  interior : m < 1
  nonsquare : ¬ ∃ q : ℚ, (q : ℝ)^2 = disc m

namespace Target
variable (u : Target D m)
include u

theorem cost : A.expected = m := u.optimal.total_iff.mp u.total

theorem parameters : Budget m :=
  ⟨u.positive,u.interior,by rw [← u.cost]; exact D.compress.expected,u.nonsquare⟩

theorem upper : A.conditionalEntropy ≤ ideal m :=
  A.upper _ u.parameters.geometry (u.cost.trans u.parameters.budget_eq.symm)

theorem achiever (hit : A.conditionalEntropy = ideal m) :
    Achiever A u.parameters.profile :=
  ⟨u.cost.trans u.parameters.budget_eq.symm,hit⟩

/-- Equality is equivalent to the actual reference posterior in every
positive cell. In particular, a cyclic cell precludes equality. -/
theorem equality_iff :
    A.conditionalEntropy = ideal m ↔ ∀ i a, A.post i a = A.refMass u.parameters.profile i a := by
  constructor
  · exact fun hit => (u.achiever hit).match_cells u.parameters.geometry
  · intro eq
    let w := u.parameters.profile
    have zero (i : Ω) : A.rowGap w i = 0 := by
      have row : A.refMass w i = A.post i := (funext (eq i)).symm
      rw [Table.rowGap,row,A.norm,sub_self,zero_add]
      apply sum_eq_zero
      intro a _
      unfold divergence
      ring
    have diff := A.decomposition w u.parameters.geometry (u.cost.trans u.parameters.budget_eq.symm)
    simp only [zero,mul_zero,sum_const_zero] at diff
    exact (sub_eq_zero.mp diff).symm

/-- Exact masses and conditional-probability preservation after the
coarsening to the three winning bits. Fin 3 indexes ranks from zero. -/
theorem projected (hit : A.conditionalEntropy = ideal m) (e : L ≃ Fin 3) (a : L) :
    A.prob (A.observed (pattern e)) = 1/6 ∧
    A.projected (pattern e) a = u.parameters.profile.rate (e a).val / 6 ∧
    A.conditional (pattern e) a = u.parameters.profile.rate (e a).val :=
  (u.achiever hit).per_permutation u.parameters.geometry D.compress e a

theorem three_bits (hit : A.conditionalEntropy = ideal m) {a b c : L}
    (d : Three a b c) :
    Three (D.byAxis a b) (D.byAxis b c) (D.byAxis c a) ∧
    (∑ i, A.mass i * A.post i a) = 1/3 ∧
    A.r a b = 1/2 ∧ A.t a b c = 1/6 ∧
    A.joint (A.edge a b) a = (2-m)/6 ∧
    A.joint (A.edge a b) b = m/6 ∧
    A.joint (A.edge a b) c = 1/6 := by
  have g := (u.achiever hit).ranked u.parameters.geometry
  have pair := g.joint_edge D.compress d
  rw [u.parameters.budget_eq] at pair
  exact ⟨g.axes D d,g.prior D.compress d,g.balanced D.compress d,g.uniform D.compress d,pair⟩

theorem need_three [Fintype I] (hit : A.conditionalEntropy = ideal m) :
    3 ≤ Fintype.card I := by
  obtain ⟨a,b,c,d⟩ := A.labels
  exact ((u.achiever hit).ranked u.parameters.geometry).three_required D d

theorem forced (hit : A.conditionalEntropy = ideal m) (i : Ω) (a b : L) :
    A.beats i a b ↔ A.post i b < A.post i a :=
  (u.achiever hit).forced u.parameters.geometry (by rw [u.parameters.budget_eq]; exact u.interior) i a b

/-- Even the original panels and their alphabets may differ. Only the
answer label space and the loss budget must be the same. -/
theorem unique (v : Target E m) (hit : A.conditionalEntropy = ideal m)
    (hit' : B.conditionalEntropy = ideal m) : A.projected = B.projected :=
  (u.achiever hit).unique (v.achiever hit') u.parameters.geometry D.compress E.compress

/-- The fixed-panel version only needs the second table to use an optimal
assignment. Its three binary minima are preserved automatically. -/
theorem same_panels {D' : Reports B I Fields} (k : D'.Optimal) (same : D.tab = D'.tab) :
    Target D' m := by
  have transfer := (u.optimal.conserved k same).symm.trans u.cost
  exact ⟨k,k.total_iff.mpr transfer,u.positive,u.interior,u.nonsquare⟩

theorem fixed_unique {D' : Reports B I Fields} (k : D'.Optimal) (same : D.tab = D'.tab)
    (hit : A.conditionalEntropy = ideal m) (hit' : B.conditionalEntropy = ideal m) :
    A.projected = B.projected :=
  u.unique (u.same_panels k same) hit hit'

end Target
end
end OrderRigidity
