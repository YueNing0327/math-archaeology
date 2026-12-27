import JointEntropy.HexReserveMidDefs
import JointEntropy.HexReserveMidPrice
import JointEntropy.NineCheckEnv

/-! The interval expressions enclose the value and derivative of the
actual price. Crossings at the joins need no float branch decision. -/

namespace JointEntropy.Hex.ReserveMid
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo_holds)

theorem zero : (q 0).Holds 0 := by convert holds_q 0 using 1; norm_num
theorem one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
theorem two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
theorem three : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
theorem four : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
theorem five : (q 5000).Holds 5 := by convert holds_q 5000 using 1; norm_num
theorem six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
theorem joinRate : (q 535).Holds 0.535 := by convert holds_q 535 using 1; norm_num
theorem initial : (q 290).Holds 0.29 := by convert holds_q 290 using 1; norm_num
theorem high : (q 350).Holds 0.35 := by convert holds_q 350 using 1; norm_num
theorem low : (q 60).Holds 0.06 := by convert holds_q 60 using 1; norm_num

private theorem capRate : (q 104715/q 100000).Holds 1.04715 := by
  convert (holds_q 104715).div (holds_q 100000) using 1
  norm_num

theorem maxI_sound {X Y : I} {x y : ℝ} (hx : X.Holds x) (hy : Y.Holds y) :
    (maxI X Y).Holds (max x y) := by
  have he : max x y = -min (-x) (-y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h), neg_neg]
    rw [max_eq_left h, min_eq_left (neg_le_neg h), neg_neg]
  rw [he]
  exact (hx.neg.cap hy.neg).neg

private theorem logJ_sound : logJ.Holds (Real.log (1+0.535)) :=
  (one.add joinRate).log _

private theorem join_sound : joinI.Holds sixT₁ := four.mul logJ_sound

private theorem cost_sound : costJ.Holds (4*((1+0.535)*Real.log (1+0.535)-0.535)) :=
  four.mul (((one.add joinRate).mul logJ_sound).sub joinRate)

private theorem curv_sound : curv.Holds sixK₁ := by
  have h := joinRate.sub initial
  rw [sixK₁, sq]
  exact (h.mul h).div (two.mul ((((high.div three).sub (low.div four)).sub joinRate).add cost_sound))

private theorem splice_sound : spliceI.Holds sixA :=
  one.add ((joinRate.sub initial).div curv_sound)

variable {T R : I} {t r : ℝ}

private theorem env_rate_sound (hr : R.Holds r) : (envRate R).Holds (sixEnvelopeSlope r) :=
  capRate.cap (maxI_sound zero
    (((hr.div four).cap ((hr.add logTwo_holds).div five)).exp.sub one))

private theorem head_sound (ht : T.Holds t) :
    (headSlope T).Holds (sixEnvelopeSlope (max sixT₁ t)) := by
  unfold headSlope
  split
  next hc =>
    rw [max_eq_left (ht.le join_sound hc), sixEnvelopeSlope_join]
    exact joinRate
  exact env_rate_sound (maxI_sound join_sound ht)

private theorem dual_eq {m : ℝ} (hm : 0 ≤ m) :
    returnDual m = (1+m)*max 0 (Real.log (1+m)-Real.log 2)-max 0 (m-1) := by
  have hp : 0 < 1+m := by positivity
  rcases le_or_gt m 1 with h|h
  · have hh : Real.log (1+m) ≤ Real.log 2 := Real.log_le_log hp (by linarith only [h])
    rw [returnDual, ite_eq_left h, max_eq_left (sub_nonpos.mpr hh),
      max_eq_left (sub_nonpos.mpr h), mul_zero, sub_zero]
  have hh : Real.log 2 ≤ Real.log (1+m) := Real.log_le_log (by norm_num) (by linarith only [h])
  rw [returnDual, ite_eq_right h.not_ge, max_eq_right (sub_nonneg.mpr hh),
    max_eq_right (sub_nonneg.mpr h.le), Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)]

private theorem gap_sound (ht : T.Holds t) (h : I) :
    let r := max sixT₁ t
    (gapI T h).Holds (sixLine (sixEnvelopeSlope r) r - sixB2 r) := by
  unfold gapI
  dsimp only
  split
  next hc =>
    rw [max_eq_left (ht.le join_sound hc), ← sixEnvelope_eq_line, sixB2_join, sub_self]
    exact zero
  have hr := maxI_sound join_sound ht
  have hm := env_rate_sound hr
  have hu := one.add hm
  have hf := hu.log h
  have hd := (hu.mul (maxI_sound zero (hf.sub logTwo_holds))).sub (maxI_sound zero (hm.sub one))
  rw [sixLine, dual_eq (sixEnvelopeSlope_mem _).1]
  exact (((hm.mul hr).sub (four.mul ((hu.mul hf).sub hm))).sub hd).sub
    ((joinRate.mul hr).sub cost_sound)

private theorem b0_sound (ht : T.Holds t) :
    (q 350*(T*T*T)/q 3000-q 60*(T*T*T*T)/q 4000).Holds (sixB0 t) := by
  rw [sixB0, show t^3 = t*t*t by ring, show t^4 = t*t*t*t by ring]
  have ht3 := (ht.mul ht).mul ht
  exact ((high.mul ht3).div three).sub ((low.mul (ht3.mul ht)).div four)

theorem slope_sound (ht : T.Holds t) (ht0 : 0 ≤ t) :
    (slopeI T).Holds (sixNegativeSlope t) := by
  rw [(price_formula ht0).1]
  have hx := one.cap ht
  have hy := maxI_sound zero ((splice_sound.cap ht).sub one)
  exact (((hx.mul hx).mul (high.sub (low.mul hx))).add (curv_sound.mul hy)).add
    ((head_sound ht).sub joinRate)

theorem price_sound (ht : T.Holds t) (ht0 : 0 ≤ t) (h : I) :
    (priceI T h).Holds (sixNegative t) := by
  rw [(price_formula ht0).2]
  have hx := one.cap ht
  have hy := maxI_sound zero ((splice_sound.cap ht).sub one)
  have hz := maxI_sound zero (ht.sub splice_sound)
  have hb := (b0_sound hx).add (initial.mul hy)
  exact ((hb.add (((curv_sound.mul hy).mul hy).div two)).add (joinRate.mul hz)).add
    (gap_sound ht h)

end JointEntropy.Hex.ReserveMid
