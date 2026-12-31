/-
SPDX-License-Identifier: Apache-2.0
Specialization: a face coefficient pays for exactly three undirected edges.
The face list is labelled; a face is never inferred from three pairwise links.
-/
import FlowTransfer

noncomputable section
namespace RectangleTransfer.Flow
open Finset
open scoped Classical

variable {X Y I : Type*} {E : X → Y → Prop}

/-- A face must have a *single* column witnessing all three incidences. -/
structure Face (E : X → Y → Prop) where
  col : Y
  a : X
  b : X
  c : X
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ha : E a col
  hb : E b col
  hc : E c col

namespace Face
variable (t : Face E)

def dart (x y : X) : Edge X := fun u v =>
  if u = x then (if v = y then 1 else 0) else 0

/-- One chosen orientation of the face. -/
def circuit (u v : X) : ℝ := dart t.a t.b u v + dart t.b t.c u v + dart t.c t.a u v

def cycle : Edge X := fun u v => t.circuit u v - t.circuit v u

lemma legal : Inside E t.col t.cycle := by
  constructor
  · intro u v
    simp [cycle]
  · intro u v nz
    have touch (p q : X) (e : ¬E p t.col) : t.cycle p q = 0 := by
      have a : p ≠ t.a := fun eq => e (eq.symm ▸ t.ha)
      have b : p ≠ t.b := fun eq => e (eq.symm ▸ t.hb)
      have c : p ≠ t.c := fun eq => e (eq.symm ▸ t.hc)
      simp [cycle,circuit,dart,a,b,c]
    constructor
    · by_contra e
      exact nz (touch u v e)
    · by_contra e
      have rev : t.cycle u v = - t.cycle v u := by simp [cycle]
      exact nz (by rw [rev,touch v u e,neg_zero])

lemma unsigned (u v : X) : |t.cycle u v| = t.circuit u v + t.circuit v u := by
  have nonneg (p q : X) : 0 ≤ t.circuit p q := by
    have h (x y) : 0 ≤ dart x y p q := by
      unfold dart
      split_ifs <;> norm_num
    exact add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)
  have disjoint : t.circuit u v = 0 ∨ t.circuit v u = 0 := by
    by_cases h₁ : u = t.a
    · subst u
      by_cases h : v = t.b
      · subst v
        right
        simp [circuit,dart,t.ab.symm,t.ac,t.bc]
      · left
        simp [circuit,dart,t.ab,t.ac,h]
    by_cases h₂ : u = t.b
    · subst u
      by_cases h : v = t.c
      · subst v
        right
        simp [circuit,dart,t.ac.symm,t.bc.symm,t.ab.symm]
      · left
        simp [circuit,dart,t.ab.symm,t.bc,h]
    by_cases h₃ : u = t.c
    · subst u
      by_cases h : v = t.a
      · subst v
        right
        simp [circuit,dart,t.ab,t.ac,t.bc.symm]
      · left
        simp [circuit,dart,t.ac.symm,t.bc.symm,h]
    left
    simp [circuit,dart,h₁,h₂,h₃]
  unfold cycle
  rcases disjoint with h|h
  · simp [h,abs_of_nonneg (nonneg v u)]
  · simp [h,abs_of_nonneg (nonneg u v)]

variable [Fintype X]

lemma in_dart (a b v : X) : (∑ u, dart a b u v) = if v=b then 1 else 0 := by
  simp [dart]

lemma out_dart (a b u : X) : (∑ v, dart a b u v) = if u=a then 1 else 0 := by
  by_cases e : u=a <;> simp [dart,e]

theorem closed : Closed t.cycle := by
  intro v
  simp only [boundary,cycle,circuit,sum_sub_distrib,sum_add_distrib,in_dart,out_dart]
  ring

theorem length_cycle : length t.cycle = 3 := by
  have total : (∑ u, ∑ v, t.circuit u v) = 3 := by
    simp only [circuit,sum_add_distrib,out_dart]
    norm_num
  have eq := length_eq t.cycle
  simp only [unsigned,sum_add_distrib] at eq
  rw [sum_comm (f:=fun u v => t.circuit v u),total] at eq
  linarith

end Face

variable [Fintype I] [Fintype X] [Fintype Y]

/-- The boundary of the signed combination of explicitly listed faces. -/
def chain (t : I → Face E) (a : I → ℝ) : Edge X :=
  fun u v => ∑ i, a i * (t i).cycle u v

/-- Face filling is deliberately stated using the sum of *coefficients*, not edge cost. -/
def AreaBound (t : I → Face E) (A : ℝ) : Prop :=
  ∀ b : Edge X, OnRows E b → Closed b →
    ∃ a : I → ℝ, chain t a = b ∧ (∑ i, |a i|) ≤ A * length b

/-- Collect all labelled faces assigned to the same column. -/
def collect (t : I → Face E) (a : I → ℝ) (c : Y) : Edge X :=
  fun u v => ∑ i, if (t i).col = c then a i * (t i).cycle u v else 0

variable (t : I → Face E) (a : I → ℝ)

omit [Fintype X] [Fintype Y] in
theorem collected_inside (c : Y) : Inside E c (collect t a c) := by
  constructor
  · intro u v
    unfold collect
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    split
    · rw [(t i).legal.1 u v,mul_neg]
    · simp
  · intro u v nz
    by_contra bad
    apply nz
    apply sum_eq_zero
    intro i _
    split
    next e =>
      have z : (t i).cycle u v = 0 := by
        by_contra nonzero
        exact bad (e ▸ (t i).legal.2 u v nonzero)
      rw [z,mul_zero]
    next => rfl

omit [Fintype Y] in
theorem collected_closed (c : Y) : Closed (collect t a c) := by
  intro v
  unfold boundary collect
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  by_cases eq : (t i).col = c
  · simp only [eq,ite_true,← mul_sum]
    have h : ∑ u, (t i).cycle u v = 0 := (t i).closed v
    rw [h,mul_zero]
  · simp [eq]

omit [Fintype X] in
theorem collected_sum : aggregate (collect t a) = chain t a := by
  funext u v
  unfold aggregate collect chain
  rw [sum_comm]
  simp

omit [Fintype Y] in
lemma length_smul (r : ℝ) (b : Edge X) :
    length (fun u v => r * b u v) = |r| * length b := by
  have e := length_eq (fun u v => r*b u v)
  simp only [abs_mul,← mul_sum,← length_eq] at e
  linarith

omit [Fintype Y] in
lemma collected_price (c : Y) :
    length (collect t a c) ≤ ∑ i, if (t i).col = c then 3 * |a i| else 0 := by
  let d := fun i u v => if (t i).col = c then a i * (t i).cycle u v else 0
  refine (aggregate_length d).trans ?_
  apply sum_le_sum
  intro i _
  by_cases h : (t i).col = c
  · simp only [d,h,ite_true,length_smul,Face.length_cycle]
    exact le_of_eq (mul_comm _ _)
  · simp [d,h,length,charge]

theorem collected_cost : (∑ c, length (collect t a c)) ≤ 3 * ∑ i, |a i| := by
  refine (sum_le_sum (s:=univ) fun c _ => collected_price t a c).trans ?_
  rw [sum_comm]
  simp [mul_sum]

theorem of_area {A : ℝ} (fill : AreaBound t A) : FillingBound E (3*A) := by
  intro b legal closed
  obtain ⟨z,hz,cost⟩ := fill b legal closed
  refine ⟨collect t z,⟨collected_inside t z,collected_closed t z,(collected_sum t z).trans hz⟩,?_⟩
  rw [mul_assoc]
  exact (collected_cost t z).trans (mul_le_mul_of_nonneg_left cost (by norm_num))

/-- Triangle area to expectation: the factors 1/2 and 3/2 use the units of (4). -/
theorem triangles {A w : ℝ} (nA : 0 ≤ A) (nw : 0 ≤ w) (fill : AreaBound t A)
    (f : Cell E → ℝ) (test : ∀ b : Box E, |delta b f| ≤ w)
    (P Q : Law E) (hr : rows P = rows Q) (hc : cols P = cols Q) :
    |expectation P f - expectation Q f| ≤ w*(1+3*A)/2 :=
  transfer (mul_nonneg (by norm_num) nA) nw (of_area t fill) f test P Q hr hc

end RectangleTransfer.Flow
