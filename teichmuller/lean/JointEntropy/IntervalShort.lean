import JointEntropy.IntervalEnvelope
import JointEntropy.IntervalShortReal
import JointEntropy.IntervalCells

/-! Soundness of a low-height cell. The height majorants are *not*
intervals enclosing the true heights: they enclose the upper bounds
proved in IntervalShortReal. We pass from those bounds to a lower bound
on the residual only after checking the sign of the loss multiplier. -/
namespace JointEntropy.Cert
open MidTall

private theorem q_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem q_eta : (q 818).Holds 0.818 := by convert holds_q 818 using 1; norm_num
private theorem q_A : (q 11480).Holds 11.48 := by convert holds_q 11480 using 1; norm_num
private theorem q_alpha : (q 520).Holds 0.52 := by convert holds_q 520 using 1; norm_num
private theorem q_beta : (q 480).Holds 0.48 := by convert holds_q 480 using 1; norm_num
private theorem q_d : (q 173).Holds 0.173 := by convert holds_q 173 using 1; norm_num
private theorem q_M : (q 1867).Holds 1.867 := by convert holds_q 1867 using 1; norm_num
private theorem q_H : (q 5210).Holds 5.21 := by convert holds_q 5210 using 1; norm_num

private theorem short_D_lower {p z : ℝ} (hz : 0 < z) :
    0.48 * X p z ≤ midShortD p z := by
  have ht : tau p z = 1/z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  rw [midShortD, X, ht, show (1:ℝ) - 0.52 = 0.48 by norm_num, midShortGamma, gamma]
  exact le_add_of_nonneg_right (by positivity)

private theorem short_J_upper {M loss z p U V : ℝ}
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (hu : midShortH p z ≤ U) (hv : midShortH₂ p z ≤ V) :
    midShortJ p z M loss ≤ U * (1+0.173+1.867*M+loss) + 5.21 * V := by
  have h : (0:ℝ) ≤ 1+0.173+1.867*M+loss := by
    rcases hM with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  exact add_le_add (mul_le_mul_of_nonneg_right hu h) (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem short_sound {M loss z p b : ℝ} {m e Z P : I} {h : List I}
    (hm : m.Holds M) (he : e.Holds loss) (hz : Z.Holds z) (hp : P.Holds p)
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (hz0 : 0 < z) (hp1 : 1 < p) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hc : short m e Z P h = true) :
    0 < 1-midShortH p z ∧
    max 0 (demand (1+M) (1-midShortH p z) (midShortD p z*b) -
      (1-midShortH p z)*cap (rate 0.173) b) ≤ midShortS p z-midShortJ p z M loss := by
  let one := q 1000
  let g := one - one/P
  let powZ := Z.pow P (hint h 0)
  let W := (one + one/powZ).pow g (hint h 1)
  let r := Z/(q 818 * q 11480)
  let disc := (one + r.pow P (hint h 2)).pow (-g) (hint h 3)
  let pay := q 520*q 11480*disc*W/Z - one/powZ
  let H₂ := q 520/q 818 * W * r.pow (P-one) (hint h 2)
  let H := ((one + powZ.low).pow g.high (hint h 4) - one) / (powZ.low*g.high)
  let lowA := (one-H).low
  let lowD := (q 480*W).low
  let J := H*(one + q 173 + q 1867*m + e) + q 5210*H₂
  change (powZ.pos && g.ok && H.ok && W.ok &&
    envelope (one+m) lowA lowD lowA one (pay-J) (h.drop 5)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hpow, hg⟩, hH⟩, hW⟩, hen⟩ := hc
  have hOne : one.Holds 1 := q_one
  have hG : g.Holds (gamma p) := hOne.sub (hOne.div hp)
  have hZ : powZ.Holds (z^p) := hz.pow hp _
  have hX : W.Holds (X p z) := by
    have ht : tau p z = 1/z^p := by rw [tau, Real.div_rpow zero_le_one hz0.le, Real.one_rpow]
    rw [X,ht]
    exact (hOne.add (hOne.div hZ)).pow hG _
  have hr : r.Holds (z/(0.818*11.48)) := hz.div (q_eta.mul q_A)
  have hdisc := (hOne.add (hr.pow hp (hint h 2))).pow hG.neg (hint h 3)
  have hpay : pay.Holds (midShortS p z) := by
    rw [short_s_eq hp1 hz0]
    exact ((((q_alpha.mul q_A).mul hdisc).mul hX).div hz).sub (hOne.div hZ)
  have hH₂ := ((q_alpha.div q_eta).mul hX).mul (hr.pow (hp.sub hOne) (hint h 2))
  have hH' := (((hOne.add powZ.holds_low).pow g.holds_high (hint h 4)).sub hOne).div
    (powZ.holds_low.mul g.holds_high)
  have hJ := (hH'.mul (((hOne.add q_d).add (q_M.mul hm)).add he)).add (q_H.mul hH₂)
  obtain ⟨ha0,hd0,_,hw,hbound⟩ := envelope_sound (hOne.add hm) (one-H).holds_low
    (q 480*W).holds_low (one-H).holds_low hOne (hpay.sub hJ) hen
  have hzlow : 0 < v powZ.lo := powZ.holds_low.pos hpow
  have hzle := (hZ ((Bool.and_eq_true _ _).mp hpow).1).1
  have hu := short_h_upper hp1 hz0 hzlow hzle (hG hg).2
  have hv := short_h₂_upper hp1 hz0
  have ha : v (one-H).lo ≤ 1-midShortH p z :=
    ((hOne.sub hH') (by exact hH)).1.trans (sub_le_sub_left hu _)
  have hd : v (q 480*W).lo ≤ midShortD p z :=
    ((q_beta.mul hX) (by exact hW)).1.trans (short_D_lower hz0)
  exact ⟨ha0.trans_le ha, mid_short_cell hM ha0 hd0 ha hd hw
    (hbound.trans (sub_le_sub_left (short_J_upper hM hu hv) _)) hb⟩

end JointEntropy.Cert
