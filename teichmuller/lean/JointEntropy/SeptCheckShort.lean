import JointEntropy.SeptCells
import JointEntropy.SeptCheckKnee
import JointEntropy.NineCheckShortReal

/-! Soundness of the seven-dimensional small-height test. Both endpoints
use the same secant bounds; the first is 1/(1+A₀), not 1/A₀. -/
namespace JointEntropy.Sept.Check
open JointEntropy.Cert Set
open JointEntropy.Nine.Check (logTwo logTwo_holds)

private theorem q_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem q_alpha : (q 700).Holds 0.70 := by convert holds_q 700 using 1; norm_num
private theorem q_A : (q 11140).Holds 11.14 := by convert holds_q 11140 using 1; norm_num
private theorem q_beta : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num
private theorem q_twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
private theorem q_half : (q 500).Holds (1/2) := by convert holds_q 500 using 1; norm_num
private theorem q_j₁ : (q 3334).Holds 3.334 := by convert holds_q 3334 using 1; norm_num
private theorem q_j₂ : (q 112).Holds 0.112 := by convert holds_q 112 using 1; norm_num

private theorem knee_mem : knee ∈ Ioc (0:ℝ) (1/2) := by
  have hA : 1 < A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  have hpos : 0 < 1+A₀ := by linarith only [hA]
  exact ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr (by linarith only [hA])⟩

theorem short_sound {z p b : ℝ} {Z P : Cert.I} {h : List Cert.I}
    (hz' : Z.Holds z) (hp' : P.Holds p) (hz : 0 < z) (hp : 1 < p)
    (hb : b ∈ Ioc (0:ℝ) 1) (hc : short Z P h = true) : Small p z b := by
  let one := q 1000
  let g := one-one/P
  let powZ := Z.pow P (hint h 0)
  let X := (one+one/powZ).pow g (hint h 1)
  let S := q 700*q 11140*X/Z - one/powZ
  let H := ((one+powZ.low).pow g.high (hint h 2)-one)/(powZ.low*g.high)
  let L := ((one+powZ.high).pow g.low (hint h 3)-one)/(powZ.high*g.low)
  let a := (one-H).low
  let d := (q 300*X).low
  change (powZ.pos && g.low.pos && g.ok && H.ok && L.ok && X.ok &&
    endTest L.low H.high a d S (one/(one+q 12000*logTwo)) (q 3334) (h.drop 4) &&
    endTest L.low H.high a d S (q 500) (q 112) (h.drop 10)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hpow,hgpos⟩,hg⟩,hH⟩,hL⟩,hXok⟩,hk₁⟩,hk₂⟩ := hc
  have hOne : one.Holds 1 := q_one
  have hG : g.Holds (midShortGamma p) := hOne.sub (hOne.div hp')
  have hZ : powZ.Holds (z^p) := hz'.pow hp' _
  have hX : X.Holds ((1+1/z^p)^midShortGamma p) := (hOne.add (hOne.div hZ)).pow hG _
  have hS : S.Holds (Sept.s p z) :=
    (((q_alpha.mul q_A).mul hX).div hz').sub (hOne.div hZ)
  have hH' := (((hOne.add powZ.holds_low).pow g.holds_high (hint h 2)).sub hOne).div
    (powZ.holds_low.mul g.holds_high)
  have hL' := (((hOne.add powZ.holds_high).pow g.holds_low (hint h 3)).sub hOne).div
    (powZ.holds_high.mul g.holds_low)
  have hzpow := hZ ((Bool.and_eq_true _ _).mp hpow).1
  have hu := Cert.short_h_upper hp hz (powZ.holds_low.pos hpow) hzpow.1 (hG hg).2
  have hv := Nine.Check.short_H₁_lower hp hz hzpow.2 (g.holds_low.pos hgpos) (hG hg).1
  have hlo : v L.lo ≤ Sept.h p z := (hL' hL).1.trans hv
  have hhi : Sept.h p z ≤ v H.hi := hu.trans (hH' hH).2
  have ha : v (one-H).lo ≤ 1-Sept.h p z :=
    ((hOne.sub hH') hH).1.trans (sub_le_sub_left hu _)
  have hd : v (q 300*X).lo ≤ D p z := ((q_beta.mul hX) hXok).1
  have hk : (one/(one+q 12000*logTwo)).Holds knee :=
    hOne.div (hOne.add (q_twelve.mul logTwo_holds))
  have he := end_sound L.holds_low H.holds_high (one-H).holds_low (q 300*X).holds_low
    hS hk q_j₁ hlo hhi ha hd knee_mem (by norm_num) hb hp hz hk₁
  exact ⟨he.1, he.2, (end_sound L.holds_low H.holds_high (one-H).holds_low
    (q 300*X).holds_low hS q_half q_j₂ hlo hhi ha hd (by norm_num) (by norm_num)
    hb hp hz hk₂).2⟩

end JointEntropy.Sept.Check
