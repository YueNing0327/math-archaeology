import Fawzi.BFinite
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # B: comparing Hilbert functions via a homogeneous denominator

Write A for the span of the observables, B for the span of all coordinates.
The reduction B^(n+1) ≤ A B^n holds above a fixed threshold by Nullstellensatz.
If Δ B ⊆ A^(d+1), one fixed power Δ^N, independent of n, works in all high
degrees. This gives the Hilbert-function sandwich with a *constant* shift.
-/

open MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K σ ι R : Type*} [Field K] [CommRing R] [Algebra K R]

theorem sourcePiece_eq_power (φ : MvPolynomial σ K →ₐ[K] R) (n : ℕ) :
    sourcePiece φ n = (Submodule.span K (Set.range (fun i => φ (X i)))) ^ n := by
  rw [sourcePiece, ← homogeneousSubmodule_one_pow, Submodule.map_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  rfl

theorem imagePiece_eq_map (v : ι → R) (n : ℕ) :
    imagePiece (K := K) v n = sourcePiece (aeval v) n := by
  rw [sourcePiece_eq_power]
  simp [imagePiece]

theorem imagePiece_mono (φ : MvPolynomial σ K →ₐ[K] R)
    (L : ι → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1) (n : ℕ) :
    imagePiece (K := K) (φ ∘ L) n ≤ sourcePiece φ n := by
  have hu : Submodule.span K (Set.range (φ ∘ L)) ≤ sourcePiece φ 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨L i, hL i, rfl⟩
  rw [sourcePiece_eq_power, pow_one] at hu
  rw [sourcePiece_eq_power]
  exact pow_le_pow_left' hu n

theorem sourcePiece_finite [Finite σ] (φ : MvPolynomial σ K →ₐ[K] R) (n : ℕ) :
    Module.Finite K (sourcePiece φ n) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg _ _ _).map _)

theorem denominator_power {A B : Submodule K R} {Δ : R} {d : ℕ}
    (hc : ∀ x ∈ B, Δ * x ∈ A ^ (d+1)) (N : ℕ) :
    ∀ x ∈ B ^ N, Δ ^ N * x ∈ A ^ (N + d*N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show n + 1 + d * (n + 1) = (n + d*n) + (d+1) by
      rw [Nat.mul_succ]; omega, pow_add]
    change B ^ n * B ≤ (A ^ (n + d*n) * A ^ (d + 1)).comap
      (LinearMap.mulLeft K (Δ ^ (n+1)))
    refine Submodule.mul_le.mpr ?_
    intro u hu v hv
    change Δ ^ (n+1) * (u * v) ∈ A ^ (n + d*n) * A ^ (d + 1)
    rw [pow_succ Δ, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (ih u hu) (hc v hv)

theorem denominator_uniform {A B : Submodule K R} {Δ : R} {d N : ℕ}
    (hc : ∀ x ∈ B, Δ * x ∈ A ^ (d+1))
    (hr : ∀ n ≥ N, B ^ (n+1) ≤ A * B ^ n) :
    ∀ n ≥ N, ∀ x ∈ B ^ n, Δ ^ N * x ∈ A ^ (n + d*N) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact denominator_power hc N
  | succ n hn ih =>
    change B ^ (n+1) ≤ (A ^ (n+1 + d*N)).comap (LinearMap.mulLeft K (Δ ^ N))
    refine (hr n hn).trans (Submodule.mul_le.mpr ?_)
    intro u hu v hv
    change Δ ^ N * (u*v) ∈ A ^ (n+1 + d*N)
    rw [mul_left_comm, show n + 1 + d*N = (n+d*N)+1 by omega, pow_succ']
    exact Submodule.mul_mem_mul hu (ih v hv)

theorem hilbert_shift [IsDomain R] [Finite σ] [Finite ι] [IsAlgClosed K]
    (φ : MvPolynomial σ K →ₐ[K] R) (L : ι → MvPolynomial σ K)
    (hL : ∀ i, (L i).IsHomogeneous 1)
    (hzero : ∀ x : σ → K, (∀ p ∈ centerSystem φ L, aeval x p = 0) → x = 0)
    {Δ : R} {d : ℕ} (hne : Δ ≠ 0)
    (hc : ∀ i : σ, Δ * φ (X i) ∈ imagePiece (K := K) (φ ∘ L) (d+1)) :
    ∃ b N : ℕ, ∀ n ≥ N,
      Module.finrank K (imagePiece (K := K) (φ ∘ L) n) ≤ Module.finrank K (sourcePiece φ n) ∧
      Module.finrank K (sourcePiece φ n) ≤
        Module.finrank K (imagePiece (K := K) (φ ∘ L) (n+b)) := by
  let A := Submodule.span K (Set.range (φ ∘ L))
  let B := Submodule.span K (Set.range (fun i => φ (X i)))
  have hc' : ∀ x ∈ B, Δ * x ∈ A ^ (d+1) := by
    change B ≤ (A ^ (d+1)).comap (LinearMap.mulLeft K Δ)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hc i
  obtain ⟨N, hN⟩ := projection_eventually_generated φ L hL hzero
  have hr : ∀ n ≥ N, B ^ (n+1) ≤ A * B ^ n := by
    intro n hn
    simpa only [sourcePiece_eq_power] using hN n hn
  refine ⟨d*N, N, ?_⟩
  intro n hn
  have := sourcePiece_finite φ n
  refine ⟨Submodule.finrank_mono (imagePiece_mono φ L hL n), ?_⟩
  have : Module.Finite K (imagePiece (K := K) (φ ∘ L) (n+d*N)) := by
    rw [imagePiece_eq_map]
    exact sourcePiece_finite _ _
  have hh : ∀ x ∈ sourcePiece φ n, (LinearMap.mulLeft K (Δ ^ N)) x ∈
      imagePiece (K := K) (φ ∘ L) (n+d*N) := by
    rw [sourcePiece_eq_power]
    exact denominator_uniform hc' hr n hn
  apply LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft K (Δ ^ N)).restrict hh)
  intro x y hxy
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero N hne) (congrArg Subtype.val hxy))

end Fawzi.B
