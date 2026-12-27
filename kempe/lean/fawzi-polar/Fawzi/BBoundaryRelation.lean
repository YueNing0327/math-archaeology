import Fawzi.BHomogenize
import Fawzi.BBody
import Fawzi.BPatch
import Fawzi.BDensity
import Fawzi.BPencilHilbert
import Fawzi.BCast
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # B: boundary equations imply relations on the whole projected rank cone

Only Gram matrices coming from the specified real open patch are used as
boundary witnesses.  Complex density is applied to a polynomial after
substitution of the explicit trace forms.
-/

noncomputable section
namespace Fawzi.B
open MvPolynomial Matrix Filter Topology

variable {m h : ℕ}

theorem relation_of_real_patch {Q : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (U₀ : Matrix (Fin m) (Fin (2*h)) ℝ)
    (hv : ∀ᶠ U in 𝓝 U₀, eval (Complex.ofReal ∘ projection ℝ m h (U * Uᵀ)) Q = 0) :
    aeval (pencilCoordinates ℂ m h) Q = 0 := by
  rw [pencilCoordinates_eval, coneQuotient_eq_zero]
  refine cone_density U₀ (aeval (pencilForms ℂ m h) Q) ?_
  filter_upwards [hv] with U hu
  change aeval (fun ij : Fin m × Fin m => ((U * Uᵀ) ij.1 ij.2 : ℂ))
    (aeval (pencilForms ℂ m h) Q) = 0
  rw [pencilForms_eval]
  change eval (projection ℂ m h ((U * Uᵀ).map Complex.ofReal)) Q = 0
  rwa [projection_map_complex]

theorem signedHomogenize_relation (h0 : 0 < h) (hm : 2*h < m)
    {P : MvPolynomial (PencilIndex m h) ℝ} (hP : BoundaryEquation (pencilSet m h) P) :
    aeval (pencilCoordinates ℂ m h) (signedHomogenize P) = 0 := by
  refine relation_of_real_patch (outerFrame hm) ?_
  filter_upwards [pencil_patch h0 hm] with U hu
  have hz : projection ℝ m h (U * Uᵀ) none ≠ 0 := hu.1.ne'
  change eval (fun i => (projection ℝ m h (U * Uᵀ) i : ℂ)) (signedHomogenize P) = 0
  rw [signedHomogenize_real_eval P _ hz]
  have hb := hP.2 _ hu.2.1
  change eval (fun i => -projection ℝ m h (U * Uᵀ) (some i) /
    projection ℝ m h (U * Uᵀ) none) P = 0 at hb
  rw [hb, Complex.ofReal_zero, mul_zero]

theorem signedHomogenize_vanishes (h0 : 0 < h) (hm : 2*h < m)
    {P : MvPolynomial (PencilIndex m h) ℝ} (hP : BoundaryEquation (pencilSet m h) P)
    (Y : Matrix (Fin m) (Fin m) ℂ) (hs : Y.IsSymm) (hr : Y.rank ≤ 2*h) :
    eval (projection ℂ m h Y) (signedHomogenize P) = 0 :=
  (pencilCoordinates_eq_zero _).mp (signedHomogenize_relation h0 hm hP) Y hs hr

/-- The degree of a generator bounds the degree of *every* real equation.
This is a lower bound for the entire boundary, not equality for the union. -/
theorem pencil_degreeBound_of_generator (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hgen : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) :
    DegreeBound (pencilSet m h) (fun d => F.totalDegree ≤ d) := by
  intro P hP
  have hd := (hgen _).mp (signedHomogenize_relation h0 hm hP)
  exact (totalDegree_le_of_dvd_of_isDomain hd (signedHomogenize_ne_zero hP.1)).trans_eq
    (signedHomogenize_totalDegree hP.1)

end Fawzi.B
