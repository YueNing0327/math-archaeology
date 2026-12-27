import JointEntropy.OctCells
import JointEntropy.OctBudgetDefs
import JointEntropy.NineCheckEnv
import JointEntropy.OctBridge
import JointEntropy.MidDeleteData

/-! A single short-height endpoint.  The numerator and the weight use
the lower height L; the losses (including 0.006 H) use the upper height H.  The sign
of the lost-label logarithmic gap follows from concavity, even at 1/2. -/
namespace JointEntropy.Oct.Check
open JointEntropy.Cert Set
open JointEntropy.Nine.Check (env env_sound logTwo logTwo_holds)

private theorem knee_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem knee_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem knee_twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
private theorem knee_F : (q 1613).Holds 1.613 := by convert holds_q 1613 using 1; norm_num
private theorem knee_chord : (q 6).Holds 0.006 := by convert holds_q 6 using 1; norm_num
private theorem knee_loss : (q 270).Holds 0.27 := by convert holds_q 270 using 1; norm_num

private theorem env_ok {u w a d n b t : I} {h : List I}
    (hc : env u w a d n b t h = true) : u.ok = true ∧ w.ok = true := by
  simp only [env, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, _⟩, _⟩, _⟩, hw⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  exact ⟨((Bool.and_eq_true _ _).mp hu).1, ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp hw).1).2⟩

private theorem loss_le {lo hi x : ℝ} (hh : lo ≤ hi) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    extraKnee lo x ≤ extraKnee hi x := by
  have hf : 0 ≤ Real.log (1-x) + 2*Real.log 2*x := by
    simpa only [prefixGap, div_one] using
      (mid_gap_bounds zero_le_one (Ioc_subset_Icc_self hx)).1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
      (by linarith only [hx.2])) hf) hx.1.le

theorem knee_sound {L H A G T X : Cert.I} {h : List Cert.I} {lo hi a d s x p z b : ℝ}
    (hL : L.Holds lo) (hH : H.Holds hi) (hA : A.Holds a)
    (hG : G.Holds d) (hT : T.Holds s) (hX : X.Holds x)
    (hlo : lo ≤ H₁ p z) (hhi : H₁ p z ≤ hi) (ha : a ≤ 1-H₁ p z)
    (hd : d ≤ D p z) (hs : s ≤ Oct.S p z-J p z)
    (hx : x ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioc (0:ℝ) 1) (hp : 1 < p) (hz : 0 < z)
    (hc : knee L H A G T X h = true) : 0 < 1-H₁ p z ∧ Endpoint p z b x := by
  let c := q 2000*logTwo
  let f := (q 1000-X).log (hint h 0) + c*X
  let m := q 1000-L*(q 1000-X)
  let u := m*(c*X).exp
  let w := q 1613*m/X
  let Q := q 1613*H*(q 1000-X)*f/X
  let t := T-q 6*H-H*q 270*((q 1000/X).cap (q 12000*logTwo))-Q
  change (f.high.ok && env u.high w.high A G A (q 1000) t (h.drop 1)) = true at hc
  have hen := ((Bool.and_eq_true _ _).mp hc).2
  obtain ⟨huok, hwok⟩ := env_ok hen
  have hcX := (knee_two.mul logTwo_holds).mul hX
  have hgap := ((knee_one.sub hX).log (hint h 0)).add hcX
  have hm := knee_one.sub (hL.mul (knee_one.sub hX))
  have hu := (hm.mul hcX.exp huok).2
  have hw := ((knee_F.mul hm).div hX hwok).2
  have hQ : Q.Holds (extraKnee hi x) :=
    (((knee_F.mul hH).mul (knee_one.sub hX)).mul hgap).div hX
  have hcap := (knee_one.div hX).cap (knee_twelve.mul logTwo_holds)
  have ht : t.Holds (s-0.006*hi-hi*0.27*min (1/x) A₀-extraKnee hi x) :=
    ((hT.sub (knee_chord.mul hH)).sub ((hH.mul knee_loss).mul hcap)).sub hQ
  obtain ⟨_, ha0, hd0, _, hw0, hupper⟩ :=
    env_sound u.holds_high w.holds_high hA hG hA knee_one ht hen
  have ha' := ha0.trans_le ha
  refine ⟨ha', ?_⟩
  have hH0 := (physical_signs hp hz).1
  have hm0 : 0 < 1-H₁ p z + H₁ p z*x := add_pos_of_pos_of_nonneg ha'
    (mul_nonneg hH0 hx.1.le)
  have hmle : 1-H₁ p z + H₁ p z*x ≤ 1-lo*(1-x) := by
    linarith only [mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1-x by linarith only [hx.2])]
  have hU : U (H₁ p z) x ≤ v u.hi :=
    (mul_le_mul_of_nonneg_right hmle (Real.exp_pos _).le).trans hu
  have hW : W (H₁ p z) x ≤ v w.hi :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmle (by norm_num)) hx.1.le).trans hw
  have hU0 : 0 < U (H₁ p z) x := mul_pos hm0 (Real.exp_pos _)
  have hW0 : 0 < W (H₁ p z) x := div_pos (mul_pos (by norm_num) hm0) hx.1
  have hbound := Nine.env_mono hU0 hW0 ha0 hd0 ha0 hw0 hU hW ha hd ha hb le_rfl
  refine (hbound.trans hupper).trans (sub_le_sub (sub_le_sub
    (sub_le_sub hs (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 0.006))) ?_)
      (loss_le hhi hx))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi (by norm_num))
    (le_min (one_div_nonneg.mpr hx.1.le)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))

end JointEntropy.Oct.Check
