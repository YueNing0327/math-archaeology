import Mathlib.LinearAlgebra.Vandermonde

/-! # B: weighted antidiagonal moments
Indices start at zero; the base of the power at row `i` is nevertheless `i+1`.
The Vandermonde argument is valid on **any** subset of one antidiagonal.
-/

namespace Fawzi.B

/-- Upper triangular positions on the antidiagonal of index `s`. -/
def upperLine (m s : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1.val + p.2.val = s ∧ p.1 ≤ p.2

/-- Off-diagonal entries occur twice in the trace pairing. -/
def weight (K : Type*) [Field K] {m : ℕ} (p : Fin m × Fin m) : K :=
  if p.1 = p.2 then 1 else 2

def moment {K : Type*} [Field K] {m : ℕ} (Z : Matrix (Fin m) (Fin m) K) (s a : ℕ) : K :=
  ∑ p ∈ upperLine m s, weight K p * ((p.1.val + 1 : ℕ) : K) ^ a * Z p.1 p.2

def MomentZero {K : Type*} [Field K] {m : ℕ} (Z : Matrix (Fin m) (Fin m) K) (h : ℕ) : Prop :=
  ∀ s a : ℕ, a < min h (upperLine m s).card → moment Z s a = 0

@[simp] theorem mem_upperLine_iff {m s : ℕ} {p : Fin m × Fin m} :
    p ∈ upperLine m s ↔ p.1.val + p.2.val = s ∧ p.1 ≤ p.2 := by
  simp [upperLine]

theorem weight_ne_zero (K : Type*) [Field K] [CharZero K] {m : ℕ} (p : Fin m × Fin m) :
    weight K p ≠ 0 := by
  unfold weight
  split
  · exact one_ne_zero
  · exact two_ne_zero

theorem weighted_unique {K : Type*} [Field K] [CharZero K] {m s : ℕ}
    (t : Finset (Fin m × Fin m)) (ht : t ⊆ upperLine m s) (v : ↥t → K)
    (hv : ∀ a : Fin t.card,
      ∑ p : ↥t, weight K p.val * ((p.val.1.val + 1 : ℕ) : K) ^ a.val * v p = 0) :
    v = 0 := by
  let e := t.equivFin.symm
  let f : Fin t.card → K := fun i => (((e i).val.1.val + 1 : ℕ) : K)
  let w : Fin t.card → K := fun i => weight K (e i).val * v (e i)
  have hf : Function.Injective f := by
    intro i j hij
    have h₁ := (mem_upperLine_iff.mp (ht (e i).property)).1
    have h₂ := (mem_upperLine_iff.mp (ht (e j).property)).1
    have h₃ : (e i).val.1.val + 1 = (e j).val.1.val + 1 := Nat.cast_injective (R := K) hij
    apply e.injective
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hw : w = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro a
    refine Eq.trans ?_ (hv a)
    apply Fintype.sum_equiv e
    intro i
    exact mul_right_comm _ _ _
  funext p
  obtain ⟨i, rfl⟩ := e.surjective p
  exact (mul_eq_zero.mp (congrFun hw i)).resolve_left (weight_ne_zero K _)

end Fawzi.B
