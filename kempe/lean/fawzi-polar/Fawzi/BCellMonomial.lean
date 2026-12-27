import Fawzi.BCells
import Fawzi.BConeProjection

/-! Ordered upper triangular monomials in the symmetric cone coordinate ring. -/

open MvPolynomial
noncomputable section
namespace Fawzi.B

def cellMonomial (K : Type*) [Field K] (q : ℕ) {m : ℕ} (e : Cell m →₀ ℕ) :
    ConeRing K (Fin m) q :=
  coneQuotient K (Fin m) q (rename Subtype.val (monomial e 1))

theorem cellMonomial_add (K : Type*) [Field K] (q : ℕ) {m : ℕ} (e f : Cell m →₀ ℕ) :
    cellMonomial K q (e+f) = cellMonomial K q e * cellMonomial K q f := by
  unfold cellMonomial
  rw [← map_mul, ← map_mul, monomial_mul_monomial, one_mul]

theorem cellMonomial_single (K : Type*) [Field K] (q : ℕ) {m : ℕ} (c : Cell m) :
    cellMonomial K q (Finsupp.single c 1) = coneQuotient K (Fin m) q (X c.val) := by
  unfold cellMonomial
  change coneQuotient K (Fin m) q (rename Subtype.val (X c)) = _
  rw [rename_X]

theorem cellMonomial_mem (K : Type*) [Field K] (q : ℕ) {m : ℕ} (e : Cell m →₀ ℕ) :
    cellMonomial K q e ∈ sourcePiece (coneQuotient K (Fin m) q) e.degree :=
  ⟨_, (isHomogeneous_monomial (1 : K) (rfl : e.degree = e.degree)).rename_isHomogeneous
    (f := Subtype.val), rfl⟩

end Fawzi.B
