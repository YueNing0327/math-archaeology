import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # B: homogeneous Cramer recovery from an overdetermined linear system

A left inverse at a single parameter gives a fixed row reduction. No injectivity
at other parameters is assumed. The polynomial identities obtained by Cramer's
rule hold even where the denominator vanishes.
-/

noncomputable section
namespace Fawzi.B

open Matrix MvPolynomial

variable {K : Type*} [Field K] {ι β γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A homogeneous determinant, with the degree allowed to depend on the column. -/
theorem det_homogeneous (A : Matrix γ γ (MvPolynomial ι K)) (d : γ → ℕ)
    (hA : ∀ i j, (A i j).IsHomogeneous (d j)) :
    A.det.IsHomogeneous (∑ j, d j) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have he : ((↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial ι K) =
      C (((Equiv.Perm.sign σ) : ℤ) : K) := by simp
  rw [he]
  exact (IsHomogeneous.prod _ _ _ (fun j _ => hA (σ j) j)).C_mul _

theorem cramer_homogeneous {d : ℕ} (A : Matrix γ γ (MvPolynomial ι K))
    (b : γ → MvPolynomial ι K) (hA : ∀ i j, (A i j).IsHomogeneous d)
    (hb : ∀ i, (b i).IsHomogeneous (d + 1)) (k : γ) :
    (A.cramer b k).IsHomogeneous (Fintype.card γ * d + 1) := by
  rw [Matrix.cramer_apply]
  have he : Fintype.card γ * d + 1 = ∑ j : γ, (d + if j = k then 1 else 0) := by
    simp [Finset.sum_add_distrib]
  rw [he]
  apply det_homogeneous
  intro i j
  rw [Matrix.updateCol_apply]
  split
  · exact hb i
  · exact hA i j

theorem eval_cramer_of_solution (A : Matrix γ γ (MvPolynomial ι K)) (b : γ → MvPolynomial ι K)
    (z : ι → K) (v : γ → K) (hv : A.map (eval z) *ᵥ v = (eval z) ∘ b) (k : γ) :
    eval z (A.cramer b k) = eval z A.det * v k := by
  rw [Matrix.cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol,
    ← Matrix.cramer_apply, ← hv, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

/-- Full column rank at one point gives a common homogeneous denominator and
homogeneous polynomial numerators of degree one higher. -/
theorem homogeneous_cramer [Fintype β] {d : ℕ}
    (A : Matrix β γ (MvPolynomial ι K)) (b : β → MvPolynomial ι K)
    (hA : ∀ i j, (A i j).IsHomogeneous d) (hb : ∀ i, (b i).IsHomogeneous (d + 1))
    (z₀ : ι → K) (h₀ : ∀ v : γ → K, A.map (eval z₀) *ᵥ v = 0 → v = 0) :
    ∃ (Δ : MvPolynomial ι K) (Q : γ → MvPolynomial ι K),
      Δ.IsHomogeneous (Fintype.card γ * d) ∧
      (∀ i, (Q i).IsHomogeneous (Fintype.card γ * d + 1)) ∧
      eval z₀ Δ ≠ 0 ∧
      ∀ (z : ι → K) (v : γ → K), A.map (eval z) *ᵥ v = (eval z) ∘ b →
        ∀ i, eval z (Q i) = eval z Δ * v i := by
  classical
  have hk : (Matrix.toLin' (A.map (eval z₀))).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact h₀ v hv
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let L := LinearMap.toMatrix' f
  have hL : L * A.map (eval z₀) = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simpa [L] using hf
  let T := L.map (C : K →+* MvPolynomial ι K)
  have hT (z : ι → K) : T.map (eval z) = L := by
    ext i j
    simp [T]
  let M := T * A
  let u := T *ᵥ b
  have hM (i j : γ) : (M i j).IsHomogeneous d := by
    unfold M
    rw [Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro k _
    exact (hA k j).C_mul _
  have hu (i : γ) : (u i).IsHomogeneous (d + 1) := by
    unfold u
    rw [Matrix.mulVec, dotProduct]
    apply IsHomogeneous.sum
    intro k _
    exact (hb k).C_mul _
  refine ⟨M.det, M.cramer u, ?_, cramer_homogeneous M u hM hu, ?_, ?_⟩
  · simpa using det_homogeneous M (fun _ => d) hM
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, show M = T * A from rfl,
      Matrix.map_mul, hT, hL, Matrix.det_one]
    exact one_ne_zero
  · intro z v hv
    apply eval_cramer_of_solution
    unfold M
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hv]
    exact funext fun i => ((eval z).map_mulVec T b i).symm

end Fawzi.B
