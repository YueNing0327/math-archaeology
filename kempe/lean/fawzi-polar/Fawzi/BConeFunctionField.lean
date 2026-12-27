import Fawzi.BConeTrdeg

/-! # B: the dimension of the rational function field on the rank cone -/

noncomputable section
namespace Fawzi.B

variable {m h r : ℕ}

theorem coneFunctionField_trdeg (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) (hh : 0 < h) :
    Algebra.trdeg K (FractionRing (ConeRing K (Fin m) (2*h))) =
      (Fintype.card (PencilIndex m h) : Cardinal) := by
  have := coneRing_domain K m (2*h)
  let R := ConeRing K (Fin m) (2*h)
  have := IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
  have hf : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective R (FractionRing R))
  rw [← trdeg_add_eq K R, trdeg_eq_zero (R := R), add_zero]
  exact coneRing_trdeg K hm hh

theorem coneFunctionField_dimension (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : m = 2*h+r) (hh : 0 < h) (hr : 0 < r) :
    Algebra.trdeg K (FractionRing (ConeRing K (Fin m) (2*h))) =
      ((m*(m+1)/2 - r*(r+1)/2 : ℕ) : Cardinal) := by
  rw [coneFunctionField_trdeg K (by omega) hh, pencilIndex_card hm hh]

end Fawzi.B
