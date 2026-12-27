import Fawzi.BCellMonomial
import Fawzi.BConePrime
import Mathlib.Algebra.CharZero.Infinite

/-! Expanding every occurrence separately gives a sum over labelled choices
of a column.  Equal exponent vectors need not correspond to equal choices;
their coefficient is the (ordinary, positive) number of preimages. -/

noncomputable section
namespace Fawzi.B
open MvPolynomial Matrix Finset

variable {m q : ℕ}

abbrev CellCopies (e : Cell m →₀ ℕ) := Σ p : Cell m, Fin (e p)

/-- The two endpoints of a diagonal cell count twice, as required in UUᵀ. -/
def gramExponent {e : Cell m →₀ ℕ} (f : CellCopies e → Fin q) : Fin m × Fin q →₀ ℕ :=
  ∑ t : CellCopies e, (Finsupp.single (t.1.val.1, f t) 1 +
    Finsupp.single (t.1.val.2, f t) 1)

variable (K : Type*) [Field K] [CharZero K]

/-- The Gram pullback descends to the cone. Only the rank bound and the
polynomial identity principle are needed here, not algebraic closedness. -/
def coneGram (m q : ℕ) : ConeRing K (Fin m) q →ₐ[K] MvPolynomial (Fin m × Fin q) K :=
  Ideal.Quotient.liftₐ _ (gramPullback K (Fin m) q) (by
    intro P hp
    apply MvPolynomial.funext
    intro x
    rw [map_zero, eval_gramPullback]
    exact hp _ (gram_mem_symmetricRankCone (Matrix.of fun i k => x (i,k))))

theorem coneGram_cellMonomial (e : Cell m →₀ ℕ) :
    coneGram K m q (cellMonomial K q e) =
      ∑ f : CellCopies e → Fin q, monomial (gramExponent f) (1 : K) := by
  change gramPullback K (Fin m) q (rename Subtype.val (monomial e (1 : K))) = _
  rw [gramPullback, bind₁, aeval_rename, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by intro i; exact pow_zero _)]
  let w : CellCopies e → Fin q → MvPolynomial (Fin m × Fin q) K :=
    fun t k => X (t.1.val.1, k) * X (t.1.val.2, k)
  have h : (∏ t : CellCopies e, ∑ j, w t j) =
      ∏ p : Cell m, (∑ j : Fin q,
        (X (p.val.1, j) : MvPolynomial (Fin m × Fin q) K) * X (p.val.2, j)) ^ e p := by
    simp only [Fintype.prod_sigma, w, prod_const, card_univ, Fintype.card_fin]
  simp only [Function.comp_apply]
  rw [← h, Fintype.prod_sum w]
  refine sum_congr rfl fun f _ => ?_
  rw [gramExponent, monomial_sum_one]
  refine prod_congr rfl fun t _ => ?_
  rw [monomial_add_single, pow_one]
  rfl

theorem coeff_coneGram_cellMonomial (e : Cell m →₀ ℕ) (s : Fin m × Fin q →₀ ℕ) :
    (coneGram K m q (cellMonomial K q e)).coeff s =
      ((univ.filter fun f : CellCopies e → Fin q => gramExponent f = s).card : K) := by
  rw [coneGram_cellMonomial, coeff_sum]
  simp only [coeff_monomial, sum_boole]

theorem coeff_coneGram_ne_zero_iff (e : Cell m →₀ ℕ) (s : Fin m × Fin q →₀ ℕ) :
    (coneGram K m q (cellMonomial K q e)).coeff s ≠ 0 ↔
      ∃ f : CellCopies e → Fin q, gramExponent f = s := by
  rw [coeff_coneGram_cellMonomial, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]

end Fawzi.B
