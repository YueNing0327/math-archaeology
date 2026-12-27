import JointEntropy.NineCells
import JointEntropy.NineBudgetDefs
import JointEntropy.NineCheckKnee
import JointEntropy.NineCheckShortReal

/-! The short certificate checks two distinct geometric breakpoints. The
same lower and upper first heights, and the same residual, work at both. -/
namespace JointEntropy.Nine.Check
open JointEntropy.Cert Set

private theorem q_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem q_eta : (q 770).Holds 0.77 := by convert holds_q 770 using 1; norm_num
private theorem q_A : (q 12240).Holds 12.24 := by convert holds_q 12240 using 1; norm_num
private theorem q_alpha : (q 415).Holds 0.415 := by convert holds_q 415 using 1; norm_num
private theorem q_beta : (q 585).Holds 0.585 := by convert holds_q 585 using 1; norm_num
private theorem q_six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
private theorem q_slope : (q 1860).Holds 1.86 := by convert holds_q 1860 using 1; norm_num
private theorem q_M : (q 506).Holds 0.506 := by convert holds_q 506 using 1; norm_num
private theorem q_H : (q 5420).Holds 5.42 := by convert holds_q 5420 using 1; norm_num
private theorem q_twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
private theorem q_half : (q 500).Holds (1/2) := by convert holds_q 500 using 1; norm_num

private theorem rho_mem : rho ∈ Ioc (0:ℝ) (1/2) := by
  have h : 0 < 12*Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact ⟨one_div_pos.mpr h, (div_le_iff₀ h).mpr (by linarith only [Real.log_two_gt_d9])⟩

private theorem short_J_upper {p z u v : ℝ} (hu : H₁ p z ≤ u) (hv : H₂ p z ≤ v) :
    J p z ≤ u*(1+1/6+1.86*0.506)+5.42*v :=
  add_le_add (mul_le_mul_of_nonneg_right hu (by norm_num))
    (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem short_sound {z p b : ℝ} {Z P : Cert.I} {h : List Cert.I}
    (hz' : Z.Holds z) (hp' : P.Holds p) (hz : 0 < z) (hp : 1 < p)
    (hb : b ∈ Ioc (0:ℝ) 1) (hc : short Z P h = true) : Small p z b := by
  let one := q 1000
  let g := one-one/P
  let powZ := Z.pow P (hint h 0)
  let V := (one+one/powZ).pow g (hint h 1)
  let r := Z/(q 770*q 12240)
  let R := (one+r.pow P (hint h 2)).pow (-g) (hint h 3)
  let s := q 415*q 12240*R*V/Z - one/powZ
  let aux := q 415/q 770*V*r.pow (P-one) (hint h 2)
  let H := ((one+powZ.low).pow g.high (hint h 4)-one)/(powZ.low*g.high)
  let L := ((one+powZ.high).pow g.low (hint h 5)-one)/(powZ.high*g.low)
  let a := (one-H).low
  let d := (q 585*V).low
  let loss := H*(one+one/q 6000+q 1860*q 506)+q 5420*aux
  change (powZ.pos && g.low.pos && g.ok && H.ok && L.ok && V.ok &&
    knee L.low H.high a d (s-loss) (one/(q 12000*logTwo)) (h.drop 6) &&
    knee L.low H.high a d (s-loss) (q 500) (h.drop 11)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hpow,hgpos⟩,hg⟩,hH⟩,hL⟩,hV⟩,hk₁⟩,hk₂⟩ := hc
  have hOne : one.Holds 1 := q_one
  have hG : g.Holds (midShortGamma p) := hOne.sub (hOne.div hp')
  have hZ : powZ.Holds (z^p) := hz'.pow hp' _
  have hX : V.Holds ((1+1/z^p)^midShortGamma p) := (hOne.add (hOne.div hZ)).pow hG _
  have hr : r.Holds (z/(0.77*12.24)) := hz'.div (q_eta.mul q_A)
  have hR := (hOne.add (hr.pow hp' (hint h 2))).pow hG.neg (hint h 3)
  have hS : s.Holds (Nine.S p z) := by
    rw [short_S_eq hp hz]
    exact ((((q_alpha.mul q_A).mul hR).mul hX).div hz').sub (hOne.div hZ)
  have haux := ((q_alpha.div q_eta).mul hX).mul (hr.pow (hp'.sub hOne) (hint h 2))
  have hH' := (((hOne.add powZ.holds_low).pow g.holds_high (hint h 4)).sub hOne).div
    (powZ.holds_low.mul g.holds_high)
  have hL' := (((hOne.add powZ.holds_high).pow g.holds_low (hint h 5)).sub hOne).div
    (powZ.holds_high.mul g.holds_low)
  have hloss := (hH'.mul ((hOne.add (hOne.div q_six)).add (q_slope.mul q_M))).add
    (q_H.mul haux)
  have hzpow := hZ ((Bool.and_eq_true _ _).mp hpow).1
  have hu := Cert.short_h_upper hp hz (powZ.holds_low.pos hpow) hzpow.1 (hG hg).2
  have hv := short_H₁_lower hp hz hzpow.2 (g.holds_low.pos hgpos) (hG hg).1
  have hlo : v L.lo ≤ H₁ p z := (hL' hL).1.trans hv
  have hhi : H₁ p z ≤ v H.hi := hu.trans (hH' hH).2
  have ha : v (one-H).lo ≤ 1-H₁ p z :=
    ((hOne.sub hH') hH).1.trans (sub_le_sub_left hu _)
  have hd : v (q 585*V).lo ≤ D p z :=
    ((q_beta.mul hX) hV).1.trans (le_add_of_nonneg_right (by positivity))
  have hs := sub_le_sub_left (short_J_upper hu (short_H₂_upper hp hz)) (Nine.S p z)
  have hk := knee_sound L.holds_low H.holds_high (one-H).holds_low (q 585*V).holds_low
    (hS.sub hloss) (hOne.div (q_twelve.mul logTwo_holds)) hlo hhi ha hd hs rho_mem hb hp hz hk₁
  exact ⟨hk.1,hk.2,(knee_sound L.holds_low H.holds_high (one-H).holds_low
    (q 585*V).holds_low (hS.sub hloss) q_half hlo hhi ha hd hs (by norm_num) hb hp hz hk₂).2⟩

end JointEntropy.Nine.Check
