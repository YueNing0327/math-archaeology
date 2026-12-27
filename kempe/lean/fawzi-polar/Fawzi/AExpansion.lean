import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Homogenization in the support value.  Work monomial by monomial: for
    exponent vector α and total degree d the numerator has bidegrees at most
    (|α|, 2|α|) in (τ,t), and the extra denominator power at most
    (d-|α|, 2(d-|α|)) in (δ,t). Thus *each* coefficient after collecting
    transverse and gap powers still has degree ≤ 2d in t. -/

noncomputable section
namespace Fawzi.A

open Polynomial

private def Fits (p : ℝ[X][X]) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k, (p.coeff k).natDegree ≤ 2 * d

private theorem fits_one : Fits 1 0 := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_one]
  split <;> simp

private theorem fits_mul {p q : ℝ[X][X]} {d e : ℕ} (hp : Fits p d) (hq : Fits q e) :
    Fits (p * q) (d + e) := by
  refine ⟨natDegree_mul_le_of_le hp.1 hq.1, fun k => ?_⟩
  rw [coeff_mul, Nat.mul_add]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le_of_le (hp.2 i.1) (hq.2 i.2)

private theorem fits_pow {p : ℝ[X][X]} (hp : Fits p 1) (k : ℕ) : Fits (p ^ k) k := by
  induction k with
  | zero => simpa using fits_one
  | succ k ih =>
    rw [pow_succ]
    exact fits_mul ih hp

private theorem fits_prod {ι : Type} (s : Finset ι) (p : ι → ℝ[X][X])
    (d : ι → ℕ) (hp : ∀ i, Fits (p i) 1) :
    Fits (∏ i ∈ s, p i ^ d i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fits_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact fits_mul (fits_pow (hp i) _) ih

private def affine (p : ℝ[X]) (a : ℝ) : ℝ[X][X] :=
  C p + C (C a) * X

private theorem fits_affine {p : ℝ[X]} (hp : p.natDegree ≤ 2) (a : ℝ) :
    Fits (affine p a) 1 := by
  unfold affine
  refine ⟨natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)), fun k => ?_⟩
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X, Nat.mul_one]
  apply natDegree_add_le_of_degree_le
  · split
    · exact hp
    · simp
  · split <;> simp

private def numerator (e f v : ℝ) : ℝ[X][X] :=
  affine (C (2 * e) * X + C f * (1 - X ^ 2)) v

private def denominator (b : ℝ) : ℝ[X][X] :=
  affine (1 + X ^ 2 - C b * (1 - X ^ 2)) 1

private theorem fits_numerator (e f v : ℝ) : Fits (numerator e f v) 1 := by
  apply fits_affine
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))

private theorem fits_denominator (b : ℝ) : Fits (denominator b) 1 := by
  apply fits_affine
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_add_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))

private def atPair (t u : ℝ) : ℝ[X][X] →+* ℝ := eval₂RingHom (evalRingHom t) u

private theorem atPair_numerator (e f v t τ : ℝ) :
    atPair t τ (numerator e f v) = 2*t*e + (1-t^2)*f + τ*v := by
  simp only [atPair, numerator, affine, coe_eval₂RingHom, eval₂_add, eval₂_C,
    eval₂_mul, eval₂_X, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X,
    eval_sub, eval_pow, eval_one]
  ring

private theorem atPair_denominator (b t δ : ℝ) :
    atPair t δ (denominator b) = 1 + t^2 - b*(1-t^2) + δ := by
  simp only [atPair, denominator, affine, coe_eval₂RingHom, eval₂_add, eval₂_C,
    eval₂_mul, eval₂_X, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X,
    eval_sub, eval_pow, eval_one, one_mul]

private theorem atPair_sum {p : ℝ[X][X]} {d : ℕ} (hp : p.natDegree ≤ d) (t u : ℝ) :
    atPair t u p = ∑ i ∈ Finset.range (d + 1), (p.coeff i).eval t * u ^ i :=
  eval₂_eq_sum_range' (evalRingHom t) (Nat.lt_succ_of_le hp) u

private theorem pair_product (p q : ℝ[X][X]) (a : ℝ) {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (t δ τ : ℝ) :
    a * atPair t τ p * atPair t δ q =
      ∑ k ∈ Finset.range (d + 1), (∑ j ∈ Finset.range (d + 1),
        (C a * (p.coeff k * q.coeff j)).eval t * δ ^ j) * τ ^ k := by
  rw [atPair_sum hp, Finset.mul_sum, Finset.sum_mul, atPair_sum hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_mul, eval_C]
  ring

private theorem clear_term {ι : Type} [Fintype ι] {d : ℕ}
    (α : ι →₀ ℕ) (hα : ∑ i, α i ≤ d) (a : ℝ) (e f v : ι → ℝ)
    (b t δ τ : ℝ) (hs : 1 + t ^ 2 - b * (1 - t ^ 2) + δ ≠ 0) :
    let s := 1 + t ^ 2 - b * (1 - t ^ 2) + δ
    s ^ d * (a * ∏ i, ((2*t*e i + (1-t^2)*f i + τ*v i)/s) ^ α i) =
      a * atPair t τ (∏ i, numerator (e i) (f i) (v i) ^ α i) *
        atPair t δ (denominator b ^ (d - ∑ i, α i)) := by
  dsimp only
  simp only [map_prod, map_pow, atPair_numerator, atPair_denominator, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hs hα, div_eq_mul_inv]
  ring

/-- Expand the homogenized polynomial in a transverse direction and in the
support gap. Neither the transverse direction nor the two plane directions
need to be coordinate vectors. -/
theorem exists_expansion {ι : Type} [Fintype ι]
    (P : MvPolynomial ι ℝ) (e f v : ι → ℝ) (b : ℝ) :
    ∃ c : ℕ → ℕ → Polynomial ℝ,
      (∀ k ≤ P.totalDegree, ∀ j ≤ P.totalDegree, (c k j).natDegree ≤ 2 * P.totalDegree) ∧
      ∀ t δ τ : ℝ,
        let s := 1 + t^2 - b*(1-t^2) + δ
        s ≠ 0 →
          s ^ P.totalDegree * MvPolynomial.eval
            (fun i => (2*t*e i + (1-t^2)*f i + τ*v i)/s) P =
          ∑ k ∈ Finset.range (P.totalDegree+1),
            (∑ j ∈ Finset.range (P.totalDegree+1), (c k j).eval t * δ ^ j) * τ ^ k := by
  let d := P.totalDegree
  let n (α : ι →₀ ℕ) := ∑ i, α i
  let p (α : ι →₀ ℕ) := ∏ i, numerator (e i) (f i) (v i) ^ α i
  let q (α : ι →₀ ℕ) := denominator b ^ (d - n α)
  have hn : ∀ α ∈ P.support, n α ≤ d := by
    intro α hα
    have h := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h
  have hp (α : ι →₀ ℕ) : Fits (p α) (n α) :=
    fits_prod Finset.univ (fun i => numerator (e i) (f i) (v i)) α
      (fun i => fits_numerator _ _ _)
  have hq (α : ι →₀ ℕ) : Fits (q α) (d - n α) :=
    fits_pow (fits_denominator b) _
  refine ⟨fun k j => ∑ α ∈ P.support,
    C (P.coeff α) * ((p α).coeff k * (q α).coeff j), ?_, ?_⟩
  · intro k _ j _
    refine natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le_of_le ((hp α).2 k) ((hq α).2 j)).trans ?_
    change 2 * n α + 2 * (d - n α) ≤ 2 * d
    rw [← Nat.mul_add, Nat.add_sub_of_le (hn α hα)]
  · intro t δ τ s hs
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    simp only [eval_finsetSum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (t := P.support)]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [clear_term α (hn α hα) (P.coeff α) e f v b t δ τ hs]
    simpa only [Finset.sum_mul] using
      pair_product (p α) (q α) (P.coeff α) ((hp α).1.trans (hn α hα))
        ((hq α).1.trans (Nat.sub_le d _)) t δ τ

end Fawzi.A
