import Fawzi.BConeProjection
import Fawzi.BProjection

/-! # B: the explicit antidiagonal pencil gives a finite morphism of affine cones -/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K : Type*} [Field K] [CharZero K] {m h : ℕ}

theorem pencil_center_misses_cone (h0 : 0 < h) (hm : 2*h < m)
    (Y : Matrix (Fin m) (Fin m) K) (hs : Y.IsSymm) (hr : Y.rank ≤ 2*h)
    (hl : ∀ i : Option (PencilIndex m h), (coefficientMatrix K i * Y).trace = 0) : Y = 0 := by
  have hz : projection K m h Y = 0 := funext hl
  by_contra hne
  exact hr.not_gt (rank_gt_of_momentZero hs
    (momentZero_of_projection_zero h0 hm hs hz) hne)

abbrev pencilCoordinates (K : Type*) [Field K] (m h : ℕ) :
    Option (PencilIndex m h) → ConeRing K (Fin m) (2*h) :=
  traceCoordinates (2*h) (coefficientMatrix K)

theorem pencil_projection_finite (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    Module.Finite ↥(Algebra.adjoin K (Set.range (pencilCoordinates K m h)))
      (ConeRing K (Fin m) (2*h)) :=
  rankCone_projection_finite _ (pencil_center_misses_cone h0 hm)

end Fawzi.B
