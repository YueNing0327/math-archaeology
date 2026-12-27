import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Finiteness.Ideal

/-! # B: projection of an affine cone away from a disjoint center

The coordinate algebra R is supplied via a presentation φ. The center hypothesis
only concerns points over the algebraically closed base field. Nullstellensatz
and homogeneous extraction give a reduction by one degree for every sufficiently
large graded piece, and thus *module* finiteness over the image algebra.
-/

open MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K σ ι R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Degree n in the source affine cone. -/
def sourcePiece (φ : MvPolynomial σ K →ₐ[K] R) (n : ℕ) : Submodule K R :=
  (homogeneousSubmodule σ K n).map φ.toLinearMap

/-- Products of n linear observables, and their linear combinations. -/
def imagePiece (v : ι → R) (n : ℕ) : Submodule K R :=
  (Submodule.span K (Set.range v)) ^ n

/-- Polynomials defining the joint zero set of the cone and the projection center. -/
def centerSystem (φ : MvPolynomial σ K →ₐ[K] R) (L : ι → MvPolynomial σ K) :
    Set (MvPolynomial σ K) :=
  {p | (φ p = 0 ∧ ∃ n, p.IsHomogeneous n) ∨ p ∈ Set.range L}

theorem homogeneous_mem_irrelevant_pow {n : ℕ} (hn : n ≠ 0)
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous n) :
    p ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ n := by
  change p ∈ (Submodule.restrictScalars K
    ((Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ n))
  rw [Submodule.restrictScalars_pow hn]
  have h := pow_le_pow_left' (Submodule.span_le_restrictScalars K
    (MvPolynomial σ K) (Set.range (X : σ → MvPolynomial σ K))) n
  rw [← homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_pow] at h
  exact h hp

theorem center_reduction_threshold [Finite σ] [IsAlgClosed K]
    (S : Set (MvPolynomial σ K)) (hzero : ∀ x : σ → K, (∀ p ∈ S, aeval x p = 0) → x = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : MvPolynomial σ K,
      p.IsHomogeneous (n+1) → p ∈ Ideal.span S := by
  have h : Ideal.span (Set.range (X : σ → MvPolynomial σ K)) ≤ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ x hx
    rw [hzero x hx, aeval_X]
    rfl
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h
    (Submodule.fg_span (Set.finite_range _))
  exact ⟨N, fun n hn _ hp => hN (Ideal.pow_le_pow_right (Nat.le_succ_of_le hn)
    (homogeneous_mem_irrelevant_pow (Nat.succ_ne_zero _) hp))⟩

/-- A convenient extraction criterion that avoids dividing in a quotient ring. -/
theorem component_mul_mem (φ : MvPolynomial σ K →ₐ[K] R) {n d : ℕ}
    {f : MvPolynomial σ K} (hf : f.IsHomogeneous d) (q : MvPolynomial σ K)
    (W : Submodule K R)
    (hmul : ∀ j, d + j = n → ∀ g : MvPolynomial σ K, g.IsHomogeneous j → φ f * φ g ∈ W) :
    φ (homogeneousComponent n (f*q)) ∈ W := by
  rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum, map_sum]
  refine W.sum_mem fun j _ => ?_
  rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous j q))]
  split
  · rename_i h
    rw [map_mul]
    exact hmul j h.symm _ (homogeneousComponent_isHomogeneous j q)
  · rw [map_zero]
    exact W.zero_mem

theorem homogeneous_center_reduction (φ : MvPolynomial σ K →ₐ[K] R)
    (L : ι → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1)
    {n : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous (n+1))
    (hmem : p ∈ Ideal.span (centerSystem φ L)) :
    φ p ∈ (Submodule.span K (Set.range (φ ∘ L))) * sourcePiece φ n := by
  let W := (Submodule.span K (Set.range (φ ∘ L))) * sourcePiece φ n
  suffices h : ∀ q, φ (homogeneousComponent (n+1) (p*q)) ∈ W by
    simpa only [mul_one, homogeneousComponent_eq_self hp] using h 1
  change p ∈ Submodule.span (MvPolynomial σ K) (centerSystem φ L) at hmem
  clear hp
  induction hmem using Submodule.span_induction with
  | mem f hf =>
    intro q
    rcases hf with ⟨hz, d, hd⟩ | ⟨i, rfl⟩
    · refine component_mul_mem φ hd q W ?_
      intro j _ g _
      rw [hz, zero_mul]
      exact W.zero_mem
    · refine component_mul_mem φ (hL i) q W ?_
      intro j hj g hg
      have he : j = n := by omega
      subst j
      exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self i))
        ⟨g, hg, rfl⟩
  | zero => intro q; simp
  | add x y _ _ hx hy =>
    intro q
    rw [add_mul, map_add, map_add]
    exact W.add_mem (hx q) (hy q)
  | smul a x _ hx =>
    intro q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx (a*q)

theorem projection_eventually_generated [Finite σ] [IsAlgClosed K]
    (φ : MvPolynomial σ K →ₐ[K] R)
    (L : ι → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hzero : ∀ x : σ → K, (∀ p ∈ centerSystem φ L, aeval x p = 0) → x = 0) :
    ∃ N : ℕ, ∀ n ≥ N, sourcePiece φ (n+1) ≤
      (Submodule.span K (Set.range (φ ∘ L))) * sourcePiece φ n := by
  obtain ⟨N, hN⟩ := center_reduction_threshold _ hzero
  refine ⟨N, ?_⟩
  rintro n hn _ ⟨p, hp, rfl⟩
  exact homogeneous_center_reduction φ L hL hp (hN n hn p hp)


/-- Actual finite generation, not just finite fibers or generic quasi-finiteness. -/
theorem projection_finite [Finite σ] [IsAlgClosed K]
    (φ : MvPolynomial σ K →ₐ[K] R) (hφ : Function.Surjective φ)
    (L : ι → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hzero : ∀ x : σ → K, (∀ p ∈ centerSystem φ L, aeval x p = 0) → x = 0) :
    Module.Finite ↥(Algebra.adjoin K (Set.range (φ ∘ L))) R := by
  let A := Algebra.adjoin K (Set.range (φ ∘ L))
  obtain ⟨N, hN⟩ := projection_eventually_generated φ L hL hzero
  let U := (Finset.range (N+1)).sup (sourcePiece φ)
  let W := Submodule.span A (U : Set R)
  have hfg : W.FG := by
    apply Submodule.FG.span
    exact Submodule.fg_finset_sup _ _ fun i _ =>
      (homogeneousSubmodule_fg σ K i).map φ.toLinearMap
  have hlow : ∀ n ≤ N, sourcePiece φ n ≤ W.restrictScalars K := by
    intro n hn
    have hu : sourcePiece φ n ≤ U :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact fun x hx => Submodule.subset_span (hu hx)
  have hall (n : ℕ) : sourcePiece φ n ≤ W.restrictScalars K := by
    induction n with
    | zero => exact hlow 0 (Nat.zero_le _)
    | succ n ih =>
      rcases le_or_gt N n with hn|hn
      · refine le_trans (hN n hn) (Submodule.mul_le.mpr ?_)
        intro u hu v hv
        have ha : Submodule.span K (Set.range (φ ∘ L)) ≤ A.toSubmodule :=
          Submodule.span_le.mpr Algebra.subset_adjoin
        exact W.smul_mem (⟨u, ha hu⟩ : A) (ih hv)
      · exact hlow _ hn
  have htop : W = ⊤ := by
    refine eq_top_iff.mpr ?_
    intro x _
    obtain ⟨p, rfl⟩ := hφ x
    rw [← sum_homogeneousComponent p, map_sum]
    exact W.sum_mem fun i _ => hall i ⟨_, homogeneousComponent_mem i p, rfl⟩
  rw [htop] at hfg
  exact Module.Finite.of_fg_top hfg

end Fawzi.B
