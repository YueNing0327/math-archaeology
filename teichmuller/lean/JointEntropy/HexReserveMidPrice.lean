import JointEntropy.HexReserveDefs

/-! Give both price and slope using only clipped variables. On the
linear piece the envelope correction is frozen at its join, hence zero. -/

namespace JointEntropy.Hex.ReserveMid

private theorem affine_piece (t : ℝ) :
    sixB0 1 + 0.29*(sixA-1) + sixK₁*(sixA-1)*(sixA-1)/2 + 0.535*(t-sixA) = sixB2 t := by
  calc
    _ = sixB1 sixA + 0.535*(t-sixA) := by rw [sixB_initial_join]; unfold sixB1; ring
    _ = _ := by rw [sixB_join]; unfold sixB2; ring

theorem price_formula {t : ℝ} (ht : 0 ≤ t) :
    let x := min 1 t
    let y := max 0 (min sixA t-1)
    let z := max 0 (t-sixA)
    let r := max sixT₁ t
    let m := sixEnvelopeSlope r
    sixNegativeSlope t = x*x*(0.35-0.06*x) + sixK₁*y + (m-0.535) ∧
    sixNegative t = sixB0 x + 0.29*y + sixK₁*y*y/2 + 0.535*z + (sixLine m r - sixB2 r) := by
  dsimp only
  rw [← sixEnvelope_eq_line, sixNegativeSlope, sixNegative]
  rcases le_or_gt t 1 with ht₁ | ht₁
  · have htA := ht₁.trans sixA_bounds.1.le
    rw [min_eq_right ht₁, min_eq_right htA, max_eq_left (sub_nonpos.mpr ht₁),
      max_eq_left (sub_nonpos.mpr htA), max_eq_left (htA.trans sixT₁_bounds.1.le),
      sixEnvelopeSlope_join, sixB2_join]
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      norm_num [sixB0]
    rw [ite_eq_right h.not_ge, ite_eq_right h.not_ge, ite_eq_left ht₁, ite_eq_left ht₁]
    constructor <;> ring
  have ht₀ := zero_lt_one.trans ht₁
  rw [min_eq_left ht₁.le, ite_eq_right ht₀.not_ge, ite_eq_right ht₀.not_ge,
    ite_eq_right ht₁.not_ge, ite_eq_right ht₁.not_ge]
  rcases le_or_gt t sixA with hA | hA
  · rw [min_eq_right hA, max_eq_right (sub_nonneg.mpr ht₁.le),
      max_eq_left (sub_nonpos.mpr hA), max_eq_left (hA.trans sixT₁_bounds.1.le),
      sixEnvelopeSlope_join, sixB2_join, ite_eq_left hA, ite_eq_left hA, sixB_initial_join]
    unfold sixB1
    constructor <;> ring
  rw [min_eq_left hA.le, max_eq_right (sub_nonneg.mpr sixA_bounds.1.le),
    max_eq_right (sub_nonneg.mpr hA.le), ite_eq_right hA.not_ge, ite_eq_right hA.not_ge,
    affine_piece]
  rcases le_or_gt t sixT₁ with hT | hT
  · rw [max_eq_left hT, sixEnvelopeSlope_join, sixB2_join, ite_eq_left hT, ite_eq_left hT]
    constructor <;> linarith only [sixSlope_join]
  rw [max_eq_right hT.le, ite_eq_right hT.not_ge, ite_eq_right hT.not_ge]
  constructor <;> linarith only [sixSlope_join]

end JointEntropy.Hex.ReserveMid
