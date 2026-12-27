import Fawzi.GenericPoint
import Fawzi.Dual
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A generic algebraic proof of the existence of a boundary equation from KKT
certificates. Specializing arbitrary functions on the boundary into one field avoids
any assumption of differentiable dependence of optimal primal or dual certificates.
-/

namespace Fawzi
open Matrix MvPolynomial

variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K] [Algebra ℝ K]

/-- Matrix product rule with an algebraic derivation. -/
theorem derivation_matrix_product (δ : Derivation ℝ K K) (A Z : Matrix κ κ K) :
    (A * Z).map δ = A * Z.map δ + A.map δ * Z := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Differentiate the annihilation constraint, contract with the transposed witness,
and use stationarity. This forces every algebraic variation of x to be tangential. -/
theorem derivation_tangent (δ : Derivation ℝ K K) (M : Matrix κ κ ℝ)
    (L : ι → Matrix κ κ ℝ) (c x : ι → K) (Z : Matrix κ κ K)
    (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm)
    (hz : (M.map (algebraMap ℝ K) + ∑ i, x i • (L i).map (algebraMap ℝ K)) * Z = 0)
    (hc : ∀ i, c i = -trace (Zᵀ * (L i).map (algebraMap ℝ K) * Z)) :
    ∑ i, c i * δ (x i) = 0 := by
  let f := algebraMap ℝ K
  let A := M.map f + ∑ i, x i • (L i).map f
  change A * Z = 0 at hz
  have hs : Aᵀ = A := by
    simp only [A, transpose_add, transpose_sum, transpose_smul, ← transpose_map, hM.eq,
      fun i => (hL i).eq]
  have ht : Zᵀ * A = 0 := by
    rw [← hs, ← transpose_mul, hz, transpose_zero]
  have ha : A.map δ = ∑ i, δ (x i) • (L i).map f := by
    ext a b
    simp only [A, f, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sum, Derivation.map_algebraMap, Derivation.leibniz,
      mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have he := derivation_matrix_product δ A Z
  rw [hz, Matrix.map_zero _ (map_zero δ)] at he
  have hh := congrArg (fun Y => trace (Zᵀ * Y)) he.symm
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, ht, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, trace_zero] at hh
  rw [ha] at hh
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul] at hh
  simp only [hc, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hh

theorem impossible_generic_contact [DecidableEq ι] (M : Matrix κ κ ℝ)
    (L : ι → Matrix κ κ ℝ) (c x : ι → K) (Z : Matrix κ κ K)
    (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm)
    (hx : dotProduct c x = 1)
    (hz : (M.map (algebraMap ℝ K) + ∑ i, x i • (L i).map (algebraMap ℝ K)) * Z = 0)
    (hc : ∀ i, c i = -trace (Zᵀ * (L i).map (algebraMap ℝ K) * Z))
    (hd : ∀ j, ∃ δ : Derivation ℝ K K, ∀ i, δ (c i) = if i = j then 1 else 0) :
    False := by
  have hzero (j : ι) : x j = 0 := by
    obtain ⟨δ, hδ⟩ := hd j
    have he := congrArg δ hx
    simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, derivation_tangent δ M L c x Z hM hL hz hc, zero_add,
      Derivation.map_one_eq_zero, hδ] at he
    simpa using he
  simp [dotProduct, hzero] at hx

/-- Certificates valid pointwise yield polynomial dependence of the coordinate
functions, even when the family of parameters carries no topology or geometry. -/
theorem dependent_of_contact {T : Type} (M : Matrix κ κ ℝ)
    (L : ι → Matrix κ κ ℝ) (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm)
    (c x : T → ι → ℝ) (Z : T → Matrix κ κ ℝ)
    (hx : ∀ t, dotProduct (c t) (x t) = 1)
    (hz : ∀ t, affineMatrix M L (x t) * Z t = 0)
    (hc : ∀ t i, c t i = -trace ((Z t)ᵀ * L i * Z t)) :
    ¬AlgebraicIndependent ℝ (fun i t => c t i) := by
  classical
  intro hind
  obtain ⟨K, k, a, φ, hδ⟩ := exists_generic_derivations _ hind
  let u := fun i t => c t i
  let v := fun i t => x t i
  let W := fun i j t => Z t i j
  let W' : Matrix κ κ K := of fun i j => φ (W i j)
  let f := algebraMap ℝ (T → ℝ)
  refine impossible_generic_contact M L (φ ∘ u) (φ ∘ v) W' hM hL ?_ ?_ ?_ hδ
  · have h : ∑ i, u i * v i = 1 := by
      funext t
      simpa only [Finset.sum_apply, Pi.mul_apply, Pi.one_apply, u, v, dotProduct] using hx t
    simpa only [dotProduct, Function.comp_apply, map_sum, map_mul, map_one]
      using congrArg φ h
  · ext p q
    have h : ∑ b, (f (M p b) + ∑ i, v i * f (L i p b)) * W b q = 0 := by
      funext t
      have ht := congrArg (fun Y : Matrix κ κ ℝ => Y p q) (hz t)
      simp only [affineMatrix, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at ht
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.zero_apply]
      exact ht
    simpa only [f, W', Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply, Matrix.map_apply,
      Function.comp_apply, map_sum, map_mul, map_zero, map_add, AlgHom.commutes]
      using congrArg φ h
  · intro i
    have h : u i = -(∑ p, ∑ q, (∑ b, W b p * f (L i b q)) * W q p) := by
      funext t
      have ht := hc t i
      simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at ht
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.neg_apply]
      exact ht
    simpa only [f, W', trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.map_apply, Function.comp_apply, map_sum, map_mul, map_neg,
      AlgHom.commutes] using congrArg φ h

/-- A KKT witness at every point of the actual polar frontier prevents vacuity of
the degree statement. No uniform formula for the witnesses is required. -/
theorem hasEquation_of_certificates {S : Set (ι → ℝ)}
    (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ)
    (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm)
    (h : ∀ c ∈ frontier (polar S), ∃ (x : ι → ℝ) (Z : Matrix κ κ ℝ),
      dotProduct c x = 1 ∧ affineMatrix M L x * Z = 0 ∧
      ∀ i, c i = -trace (Zᵀ * L i * Z)) :
    HasEquation S := by
  let T := ↥(frontier (polar S))
  choose x Z hx hz hc using fun t : T => h t.val t.property
  have hd := dependent_of_contact M L hM hL (fun t : T => t.val) x Z hx hz hc
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨P, hp, hn⟩ := hd
  refine ⟨P, hn, fun c hc => ?_⟩
  let t : T := ⟨c, hc⟩
  have he := congrArg (Pi.evalAlgHom ℝ (fun _ : T => ℝ) t) hp
  rw [comp_aeval_apply, map_zero] at he
  exact he

theorem hasEquation_of_posDef {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm) (hB : Body (spectrahedron M L)) :
    HasEquation (spectrahedron M L) := by
  apply hasEquation_of_certificates M L _ hL (fun _ hc => dual_certificate hM hL hB hc)
  simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

end Fawzi
