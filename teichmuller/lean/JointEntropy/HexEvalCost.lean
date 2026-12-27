import JointEntropy.HexEvalTest
import JointEntropy.HexCheckWitness

/-! Soundness of the dual costs on a ticket. The two formulas for
the fee agree at the switch. An exactly zero coefficient suppresses
the logarithm before division, including a zero denominator. -/

namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Hex.Check (eqI_sound face face_holds)
open JointEntropy.Hex.ReserveMid (maxI maxI_sound zero one)

theorem tick_holds (j : ℤ) : (tick j).Holds ((j:ℝ)/100000000) := by
  intro _
  simp only [tick, Cert.v, Cert.S]
  push_cast
  constructor <;> apply le_of_eq <;> ring

private theorem fee_d : (q 157).Holds 0.157 := by convert holds_q 157 using 1; norm_num
private theorem fee_logD : logD.Holds (Real.log 0.157) := fee_d.log _
private theorem fee_logB : logB.Holds (Real.log 0.015) := by
  have h : (q 15).Holds 0.015 := by convert holds_q 15 using 1; norm_num
  exact h.log _
private theorem fee_face : face.Holds F := face_holds
private theorem fee_logF : logF.Holds (Real.log F) := fee_face.log _
private theorem fee_cap : (q 8690).Holds 8.69 := by convert holds_q 8690 using 1; norm_num

private theorem fee_right {n r : ℝ} (h : 0.157*n ≤ r) :
    dualFee n r = 0.157*n + r*(Real.log (r/n)-1) := by
  unfold dualFee
  split
  next h' =>
    rw [le_antisymm h' h]
    by_cases hn : n = 0
    · simp [hn]
    rw [mul_div_cancel_right₀ _ hn]
    ring
  next => rfl

theorem fee_sound {N R : I} {n r : ℝ} (hn : N.Holds n) (hr : R.Holds r) (h : I) :
    (feeI N R h).Holds (dualFee n r) := by
  have ha := fee_d.mul hn
  unfold feeI
  dsimp only
  split
  next he =>
    rw [dualFee, ite_eq_left (hr.le ha he)]
    exact hr.mul fee_logD
  split
  next he =>
    rw [fee_right (ha.le hr he)]
    exact ha.add (hr.mul (((hr.div hn).log h).sub one))
  next => intro hbad; contradiction

private theorem timesLog_sound {A B : I} {a b : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (h : I) :
    (timesLog A B h).Holds (a*Real.log (a/b)) := by
  unfold timesLog
  split
  next he =>
    rw [eqI_sound ha zero he, zero_mul]
    exact zero
  next => exact ha.mul ((ha.div hb).log h)

private theorem duel_envelope {k K g w : I} {x X a y : ℝ}
    (hk : k.Holds x) (hK : K.Holds X) (hg : g.Holds a) (hw : w.Holds y) (h : List I) :
    (maxI (timesLog (g*k+w) (g*K) (hint h 1)-w)
      (timesLog (face*g*k+w) (g*K) (hint h 2)-face*g*k*logF-w)).Holds (B x X a y) := by
  have ht := hg.mul hK
  have hf := (fee_face.mul hg).mul hk
  unfold B
  apply maxI_sound
  · simp only [label, one_mul, Real.log_one, mul_zero, sub_zero]
    exact (timesLog_sound ((hg.mul hk).add hw) ht _).sub hw
  · exact ((timesLog_sound (hf.add hw) ht _).sub (hf.mul fee_logF)).sub hw

theorem duel_sound {k K g D R v w : I} {x X a d r b y : ℝ}
    (hk : k.Holds x) (hK : K.Holds X) (hg : g.Holds a) (hD : D.Holds d)
    (hR : R.Holds r) (hv : v.Holds b) (hw : w.Holds y) (low : Bool) (h : List I) :
    (duelI low k K g D R v w h).Holds (duel low x X a d r b y) := by
  cases low with
  | true =>
    exact ((duel_envelope hk hK hg (hv.add hR) h).sub (fee_cap.mul hg)).add (hR.mul fee_logB)
  | false =>
    have he : (timesLog (w+R) (D*K) (hint h 3) - (w+R)).Holds (E (y+r) (d*X)) := by
      rw [E, mul_sub, mul_one]
      exact (timesLog_sound (hw.add hR) (hD.mul hK) _).sub (hw.add hR)
    exact (duel_envelope hk hK hg (hv.sub hw) h).add he

end JointEntropy.Hex.Eval.Check

