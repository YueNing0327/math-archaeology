import Fawzi.BConePrime
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Interval.Set.Infinite

open Matrix MvPolynomial Metric Filter Topology Set

noncomputable section
namespace Fawzi.B

/-- A polynomial with complex coefficients vanishing on a real neighborhood
is zero. Use an open box and univariate uniqueness in each coordinate. -/
theorem eq_zero_of_real_open {σ : Type*} [Fintype σ] {x₀ : σ → ℝ}
    (P : MvPolynomial σ ℂ)
    (hv : ∀ᶠ x in 𝓝 x₀, eval (fun i => (x i : ℂ)) P = 0) :
    P = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hv
  let S := fun i => Complex.ofReal '' ball (x₀ i) ε
  have hS : ∀ i, (S i).Infinite := by
    intro i
    apply Set.Infinite.image Complex.ofReal_injective.injOn
    rw [Real.ball_eq_Ioo]
    exact Ioo_infinite ((sub_lt_self _ hε).trans (lt_add_of_pos_right _ hε))
  refine MvPolynomial.funext_set S hS ?_
  intro z hz
  have hreal : ∀ i, ∃ t ∈ ball (x₀ i) ε, (t : ℂ) = z i := mem_univ_pi.mp hz
  choose t ht hcast using hreal
  have hmem : t ∈ ball x₀ ε := by rw [ball_pi _ hε]; exact mem_univ_pi.mpr ht
  rw [map_zero, ← _root_.funext hcast]
  exact hb hmem

variable {α : Type*} [Fintype α] {q : ℕ}

/-- Every real open patch of the Gram parametrization has complex Zariski-dense
image in the symmetric rank cone, including its singular strata. -/
theorem cone_density (U₀ : Matrix α (Fin q) ℝ) (P : MvPolynomial (α × α) ℂ)
    (hv : ∀ᶠ U in 𝓝 U₀, eval (fun ij => ((U * Uᵀ) ij.1 ij.2 : ℂ)) P = 0) :
    ∀ y ∈ symmetricRankCone ℂ α q, eval y P = 0 := by
  let X₀ : α × Fin q → ℝ := fun p => U₀ p.1 p.2
  let f : (α × Fin q → ℝ) → Matrix α (Fin q) ℝ :=
    fun x => Matrix.of fun i k => x (i,k)
  have hf : Continuous f := continuous_matrix fun i k => continuous_apply (i,k)
  have hzero : gramPullback ℂ α q P = 0 := by
    apply eq_zero_of_real_open (x₀ := X₀)
    filter_upwards [(hf.tendsto X₀).eventually hv] with x hx
    rw [eval_gramPullback]
    simpa only [f, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Complex.ofReal_sum, Complex.ofReal_mul] using hx
  have hP : P ∈ vanishingIdeal ℂ (symmetricRankCone ℂ α q) := by
    rw [vanishingIdeal_symmetricRankCone_eq_ker, RingHom.mem_ker]
    exact hzero
  exact fun y hy => hP y hy

end Fawzi.B
