import Fawzi.BHilbertCount
import Fawzi.BIndependent
import Fawzi.BStraighten
import Fawzi.BPencilHilbert

/-! The Hilbert function of the symmetric cone itself. Both spanning and
linear independence are needed here; neither is deduced from dimension. -/

namespace Fawzi.B

theorem coneHilbert_eq_card (K : Type*) [Field K] [CharZero K] (m q k : ℕ) :
    coneHilbert K m q k = Nat.card (StandardExponent m q k) := by
  let := standardExponent_finite m q k
  let := Fintype.ofFinite (StandardExponent m q k)
  rw [coneHilbert, sourcePiece_eq_span_standard, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (standard_degree_linearIndependent K m q k)

theorem standardHilbert_eval_cone (K : Type*) [Field K] [CharZero K]
    (m q : ℕ) {k : ℕ} (hk : 0 < k) :
    (standardHilbert m q).eval (k : ℝ) = coneHilbert K m q k := by
  rw [standardHilbert_eval m q hk, coneHilbert_eq_card]

end Fawzi.B
