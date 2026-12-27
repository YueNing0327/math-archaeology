import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # B: differentiating a projected rank-cone equation
The proof is algebraic over any characteristic-zero field.
-/

noncomputable section
namespace Fawzi.B
open Matrix MvPolynomial

variable {K : Type*} [Field K] {ι α β : Type*} [Fintype ι]

/-- The first-order term of substitution along a quadratic path. -/
theorem quadratic_chain_rule (F : MvPolynomial ι K) (a b c : ι → K)
    (u : ι → Polynomial K)
    (hu : ∀ t, (fun i => Polynomial.eval t (u i)) = a + t • b + (t * t) • c)
    (hu' : ∀ i, Polynomial.eval 0 (Polynomial.derivative (u i)) = b i) :
    Polynomial.eval 0 (Polynomial.derivative (eval₂Hom Polynomial.C u F)) =
      ∑ i, eval a (pderiv i F) * b i := by
  classical
  have h₀ (G : MvPolynomial ι K) :
      Polynomial.eval 0 (eval₂Hom Polynomial.C u G) = eval a G := by
    rw [coe_eval₂Hom, polynomial_eval_eval₂, hu, zero_mul, zero_smul, zero_smul, add_zero, add_zero]
    have hC : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K := by
      ext x
      simp
    rw [hC]
    rfl
  induction F using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, h₀, h₀, eval_X, eval₂Hom_X', hu']
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ h
        simp [pderiv_X_of_ne (Ne.symm h)]
      · simp

theorem quadratic_tangent [Infinite K] (F : MvPolynomial ι K) (a b c : ι → K)
    (hf : ∀ t : K, eval (a + t • b + (t * t) • c) F = 0) :
    ∑ i, eval a (pderiv i F) * b i = 0 := by
  let u := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i) +
    (Polynomial.X * Polynomial.X) * Polynomial.C (c i)
  have hu (t : K) : (fun i => Polynomial.eval t (u i)) = a + t • b + (t * t) • c := by
    funext i
    simp [u, mul_comm t (b i)]
  have hu' (i : ι) : Polynomial.eval 0 (Polynomial.derivative (u i)) = b i := by
    simp [u, Polynomial.derivative_mul]
  have hz : eval₂Hom Polynomial.C u F = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, coe_eval₂Hom, polynomial_eval_eval₂, hu]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext x
      simp
    rw [hC]
    exact hf t
  rw [← quadratic_chain_rule F a b c u hu hu', hz, map_zero, Polynomial.eval_zero]


def normal (A : ι → Matrix α α K) (F : MvPolynomial ι K) :
    Matrix α α (MvPolynomial ι K) :=
  Matrix.of fun i j => ∑ k, C (A k i j) * pderiv k F

theorem normal_homogeneous (A : ι → Matrix α α K) {F : MvPolynomial ι K}
    {d : ℕ} (hf : F.IsHomogeneous d) (i j : α) :
    (normal A F i j).IsHomogeneous (d - 1) := by
  unfold normal
  rw [Matrix.of_apply]
  apply IsHomogeneous.sum
  intro k _
  exact (hf.pderiv (i := k)).C_mul _

theorem normal_eval (A : ι → Matrix α α K) (F : MvPolynomial ι K) (z : ι → K) :
    (normal A F).map (eval z) = ∑ k, eval z (pderiv k F) • A k := by
  ext i j
  simp [normal, Matrix.sum_apply, mul_comm]

theorem normal_isSymm {A : ι → Matrix α α K} (hA : ∀ k, (A k).IsSymm)
    (F : MvPolynomial ι K) (z : ι → K) :
    ((normal A F).map (eval z)).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [normal, Matrix.map_apply, Matrix.of_apply, fun k => (hA k).apply i j]

variable [Fintype α] [Fintype β]

/-- Trace pairing sees the full symmetric first variation. -/
theorem annihilate_of_trace_variations [CharZero K]
    {N : Matrix α α K} (hN : N.IsSymm) {B : Matrix β β K} (hB : B.IsSymm)
    (U : Matrix α β K)
    (hv : ∀ V : Matrix α β K, (N * (U * B * Vᵀ + V * B * Uᵀ)).trace = 0) :
    N * U * B = 0 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro W
  have heq : (N * (Wᵀ * B * Uᵀ)).trace = (N * (U * B * W)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      hN.eq, hB.eq, Matrix.trace_mul_comm, Matrix.mul_assoc U]
  have hw := hv Wᵀ
  rw [Matrix.transpose_transpose, Matrix.mul_add, Matrix.trace_add, heq, ← two_mul] at hw
  rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.mul_assoc N, Matrix.mul_assoc N]
  exact (mul_eq_zero.mp hw).resolve_left two_ne_zero

omit [Fintype α] in
/-- Vary a factor without leaving the symmetric rank cone. -/
theorem congruence_expand (U V : Matrix α β K) (B : Matrix β β K) (t : K) :
    (U + t • V) * B * (U + t • V)ᵀ =
      U * B * Uᵀ + t • (U * B * Vᵀ + V * B * Uᵀ) + (t * t) • (V * B * Vᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  simp only [add_assoc]

/-- Tangency to the image forces the pulled-back normal to kill U B. -/
theorem normal_mul_congruence [CharZero K] {A : ι → Matrix α α K}
    (hA : ∀ i, (A i).IsSymm)
    (L : Matrix α α K →ₗ[K] (ι → K)) (hL : ∀ Y i, L Y i = (A i * Y).trace)
    (F : MvPolynomial ι K) {B : Matrix β β K} (hB : B.IsSymm)
    (hf : ∀ V : Matrix α β K, eval (L (V * B * Vᵀ)) F = 0)
    (U : Matrix α β K) :
    (normal A F).map (eval (L (U * B * Uᵀ))) * U * B = 0 := by
  refine annihilate_of_trace_variations (normal_isSymm hA _ _) hB U ?_
  intro V
  let T := U * B * Vᵀ + V * B * Uᵀ
  have hv (t : K) : eval (L (U * B * Uᵀ) + t • L T + (t * t) • L (V * B * Vᵀ)) F = 0 := by
    rw [← L.map_smul, ← L.map_smul, ← map_add, ← map_add,
      show T = _ from rfl, ← congruence_expand]
    exact hf _
  have ht := quadratic_tangent F _ _ _ hv
  rw [normal_eval, Matrix.sum_mul, Matrix.trace_sum]
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← hL] using ht



/-- Relation on all Gram inputs: the normal kills every column of the factor. -/
theorem normal_mul_factor [CharZero K] {A : ι → Matrix α α K}
    (hA : ∀ i, (A i).IsSymm)
    (L : Matrix α α K →ₗ[K] (ι → K)) (hL : ∀ Y i, L Y i = (A i * Y).trace)
    (F : MvPolynomial ι K)
    (hf : ∀ V : Matrix α β K, eval (L (V * Vᵀ)) F = 0)
    (U : Matrix α β K) :
    (normal A F).map (eval (L (U * Uᵀ))) * U = 0 := by
  classical
  simpa only [Matrix.mul_one] using normal_mul_congruence hA L hL F
    (B := 1) (by exact Matrix.isSymm_one) (fun V => by simpa using hf V) U

/-- Relation on the cone: the identity holds on all fibers, even the exceptional ones. -/
theorem normal_mul [CharZero K] {A : ι → Matrix α α K}
    (hA : ∀ i, (A i).IsSymm)
    (L : Matrix α α K →ₗ[K] (ι → K)) (hL : ∀ Y i, L Y i = (A i * Y).trace)
    (F : MvPolynomial ι K) {q : ℕ}
    (hf : ∀ Y : Matrix α α K, Y.IsSymm → Y.rank ≤ q → eval (L Y) F = 0)
    (Y : Matrix α α K) (hs : Y.IsSymm) (hr : Y.rank ≤ q) :
    (normal A F).map (eval (L Y)) * Y = 0 := by
  classical
  have hv (V : Matrix α α K) : eval (L (V * Y * Vᵀ)) F = 0 := by
    apply hf
    · simp [Matrix.IsSymm, Matrix.transpose_mul, hs.eq, Matrix.mul_assoc]
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  simpa using normal_mul_congruence hA L hL F hs hv 1

end Fawzi.B
