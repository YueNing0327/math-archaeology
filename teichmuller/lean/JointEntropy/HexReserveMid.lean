import JointEntropy.HexReserveMidEval
import JointEntropy.HexReserveMidLaws
import JointEntropy.CellsHexReserve

/-! six-normal §5 (6), the closed middle interval. On each leaf the
left endpoint pays even after adding 10⁻⁶ to the required amount; the
right endpoint supplies the available balance. The monotonicities are
proved for the actual joined price, not for interpolated samples. -/

open Set
namespace JointEntropy.Hex
namespace ReserveMid
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo_holds)

variable {B : I} {b : ℝ}

private theorem shift_sound (hb : B.Holds b) : (shiftI B).Holds (shift b) :=
  logTwo_holds.cap (((one.div six).mul (one.sub hb)).div hb)

private theorem upper_sound (hb : B.Holds b) (hb₀ : b ∈ Ioc (0:ℝ) 1) (h : I) :
    (upperI B h).Holds (upper b) := by
  have hξ := shift_sound hb
  have hm := slope_sound ((hb.log h).neg.add hξ) (point_nonneg hb₀)
  have hw := maxI_sound (hm.sub hb) zero
  exact ((one.add hξ).mul hm).add ((hw.mul hw).div two)

private theorem lower_sound (hb : B.Holds b) (hb₀ : b ∈ Ioc (0:ℝ) 1) (h k : I) :
    (lowerI B h k).Holds (lower b) := by
  have hf := hb.log h
  have ht := hf.neg.add (shift_sound hb)
  exact ((hb.sub one).sub hf).add (price_sound ht (point_nonneg hb₀) k)

private theorem eps : (q 1/q 1000000).Holds 0.000001 := by
  convert (holds_q 1).div (holds_q 1000000) using 1
  norm_num

theorem test_sound {p : I} {h : List I} (hb : B.Holds b) (hc : test B p h = true) :
    upper b + 0.000001 < lower b := by
  simp only [test, Bool.and_eq_true] at hc
  obtain ⟨⟨hpos,hle⟩,hgap⟩ := hc
  have hok := (Bool.and_eq_true _ _).mp (show B.ok && decide (0 < B.lo) = true from hpos)
  have hi := hb hok.1
  have hleft : v B.lo ∈ Ioc (0:ℝ) 1 :=
    ⟨B.holds_low.pos hpos, hi.1.trans (hb.le one hle)⟩
  have hright : v B.hi ∈ Ioc (0:ℝ) 1 :=
    ⟨(hb.pos hpos).trans_le hi.2, B.holds_high.le one hle⟩
  have hb₀ : b ∈ Ioc (0:ℝ) 1 := ⟨hb.pos hpos, hb.le one hle⟩
  have hu := upper_sound B.holds_low hleft (hint h 0)
  have hl := lower_sound B.holds_high hright (hint h 1) (hint h 2)
  exact lt_of_le_of_lt (add_le_add_left (upper_anti hleft hb₀ hi.1) _) <|
    lt_of_lt_of_le ((hu.add eps).lt hl hgap) (lower_anti hb₀ hright hi.2)

end ReserveMid

open ReserveMid

theorem reserve_middle_strict (β : ℝ) (hβ : β ∈ Icc (0.05:ℝ) 0.98) :
    let ξ := min (Real.log 2) ((1/6)*(1-β)/β)
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) + 0.000001 <
      β-1-Real.log β+saved β (-Real.log β+ξ) := by
  have hb : (Cert.bounds 50 980).Holds β := Cert.bounds_holds (by norm_num at hβ ⊢; exact hβ)
  obtain ⟨_, _, _, hx, _, hc⟩ := certified.sound hb ReserveMid.zero
  have h := test_sound hx hc
  dsimp only [upper, lower, point, shift] at h
  dsimp only [saved]
  rw [sq]
  linarith only [h]

theorem reserve_middle : ∀ β ∈ Icc (0.05:ℝ) 0.98,
    let ξ := min (Real.log 2) ((1/6)*(1-β)/β)
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) ≤ β-1-Real.log β+saved β (-Real.log β+ξ) := by
  intro β hβ ξ
  exact le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 0.000001))
    (reserve_middle_strict β hβ).le

end JointEntropy.Hex
