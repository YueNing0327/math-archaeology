import JointEntropy.SeptLinear
import JointEntropy.NineBridge
import JointEntropy.MidDeleteData

/-!
Soundness of the two short-height endpoints in dimension seven.
Both envelope tests use the same upper weight W. The linear test
uses the lower K, while the logarithmic test uses the upper numerator.
The fixed credit 0.20 h is rounded down; the gap loss is rounded up.
-/
namespace JointEntropy.Sept.Check
open JointEntropy.Cert Set
open JointEntropy.Nine.Check (env env_sound logTwo logTwo_holds)

private theorem end_zero : (q 0).Holds 0 := by convert holds_q 0 using 1; norm_num
private theorem end_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem end_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem end_six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
private theorem end_F : (q 1776).Holds 1.776 := by convert holds_q 1776 using 1; norm_num
private theorem end_L : (q 1860).Holds 1.86 := by convert holds_q 1860 using 1; norm_num
private theorem end_M : (q 776).Holds 0.776 := by convert holds_q 776 using 1; norm_num
private theorem end_cost : (q 25).Holds 0.025 := by convert holds_q 25 using 1; norm_num
private theorem end_credit : (q 200).Holds 0.20 := by convert holds_q 200 using 1; norm_num

theorem end_sound {L H A G T X J : Cert.I} {hints : List Cert.I} {lo hi a d x j p z b : ℝ}
    (hL : L.Holds lo) (hH : H.Holds hi) (hA : A.Holds a)
    (hG : G.Holds d) (hT : T.Holds (Sept.s p z)) (hX : X.Holds x) (hJ : J.Holds j)
    (hlo : lo ≤ Sept.h p z) (hhi : Sept.h p z ≤ hi)
    (ha : a ≤ 1-Sept.h p z) (hd : d ≤ D p z)
    (hx : x ∈ Ioc (0:ℝ) (1/2)) (hj : 0 ≤ j) (hb : b ∈ Ioc (0:ℝ) 1)
    (hp : 1 < p) (hz : 0 < z)
    (hc : endTest L H A G T X J hints = true) :
    0 < 1-Sept.h p z ∧ Endpoint p z b x j := by
  let cx := q 2000*logTwo*X
  let f := (q 1000-X).log (hint hints 0) + cx
  let m := q 1000-L*(q 1000-X)
  let u := m*cx.exp
  let w := q 1776*m/X
  let k := q 1776/(X*cx.exp)
  let t := T-H*(q 1000+q 1000/q 6000+q 1860*q 776+J+q 25+q 1776*(q 1000-X)*f/X)
  change (f.ok && w.ok && u.ok && k.ok && (q 0).le t &&
    linear w.high k.low A G t (hints.drop 1) &&
    env u.high w.high A G A (q 1000) (t+q 200*L) (hints.drop 2)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨_,hwok⟩,huok⟩,hkok⟩,htok⟩,hlin⟩,henv⟩ := hc
  have hcx := (end_two.mul logTwo_holds).mul hX
  have hf := ((end_one.sub hX).log (hint hints 0)).add hcx
  have hm := end_one.sub (hL.mul (end_one.sub hX))
  have hu := (hm.mul hcx.exp huok).2
  have hw := ((end_F.mul hm).div hX hwok).2
  have hk := (end_F.div (hX.mul hcx.exp) hkok).1
  let loss := 1+1/6+1.86*0.776+j+0.025+1.776*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x
  have ht : t.Holds (Sept.s p z-hi*loss) := hT.sub (hH.mul
    (((((end_one.add (end_one.div end_six)).add (end_L.mul end_M)).add hJ).add end_cost).add
      (((end_F.mul (end_one.sub hX)).mul hf).div hX)))
  have ht₀ := end_zero.le ht htok
  obtain ⟨ha₀,hk₀,hd₀,hline⟩ := linear_sound w.holds_high k.holds_low hA hG ht hb hlin
  obtain ⟨_,_,_,_,hw₀,hupper⟩ := env_sound u.holds_high w.holds_high hA hG hA
    end_one (ht.add (end_credit.mul hL)) henv
  have hgap : 0 ≤ Real.log (1-x)+2*Real.log 2*x := by
    simpa only [prefixGap, div_one] using
      (mid_gap_bounds zero_le_one (Ioc_subset_Icc_self hx)).1
  have hloss : 0 ≤ loss := by
    have hx' : 0 ≤ 1-x := by linarith only [hx.2]
    have hx0 := hx.1
    unfold loss
    positivity
  have hcost : Sept.s p z-hi*loss ≤ Sept.s p z-jCost p z x j :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hhi hloss)
  have ha' := ha₀.trans_le ha
  have hh : 0 ≤ Sept.h p z := (Nine.physical_signs hp hz).1
  have hm0 : 0 < 1-Sept.h p z+Sept.h p z*x :=
    add_pos_of_pos_of_nonneg ha' (mul_nonneg hh hx.1.le)
  have hmle : 1-Sept.h p z+Sept.h p z*x ≤ 1-lo*(1-x) := by
    linarith only [mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1-x by linarith only [hx.2])]
  have hU := (mul_le_mul_of_nonneg_right hmle (Real.exp_pos _).le).trans hu
  have hW := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmle (by norm_num : (0:ℝ) ≤ 1.776)) hx.1.le).trans hw
  have hcap : 0 ≤ cap (1/A₀) b := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold cap A₀
    exact le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  refine ⟨ha', max_le (ht₀.trans hcost) (max_le ?_ ?_)⟩
  · have hX' := add_le_add ha (mul_le_mul_of_nonneg_right hd hb.1.le)
    have hX₀ : 0 ≤ a+d*b := add_nonneg ha₀.le (mul_nonneg hd₀.le hb.1.le)
    exact (sub_le_sub (sub_le_sub hW (mul_le_mul hk hX' hX₀ (hk₀.le.trans hk)))
      (mul_le_mul_of_nonneg_right ha hcap)).trans (hline.trans hcost)
  · have hbound := Nine.env_mono (mul_pos hm0 (Real.exp_pos _))
      (div_pos (mul_pos (by norm_num) hm0) hx.1) ha₀ hd₀ ha₀ hw₀ hU hW ha hd ha hb le_rfl
    have hlog := (le_max_right _ _).trans (hbound.trans hupper)
    exact (sub_le_iff_le_add.mpr (hlog.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlo (by norm_num))))).trans hcost

end JointEntropy.Sept.Check

