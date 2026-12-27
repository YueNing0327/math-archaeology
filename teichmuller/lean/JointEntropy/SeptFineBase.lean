import JointEntropy.SeptDefs
import JointEntropy.PairCurve
import JointEntropy.PairProfile
import JointEntropy.LowPrice

/-! Basic profiles use a coarse defect only to provide their elementary
regularity. The fine estimate is recorded separately and is preserved
when a row of nonnegative weight is attached. -/
open Set
namespace JointEntropy.Sept

variable {q : ℝ}

theorem offset_mem (hq : admissible q) (t : ℝ) :
    Low.offset (tariff hq) t ∈ Icc (0:ℝ) 0.776 := by
  have h := Low.price_extra (tariff hq) t
  rw [show (tariff hq).F-1 = 0.776 by norm_num [tariff]] at h
  exact h

theorem controlled (hq : admissible q) :
    Pairing.Controlled chargePlan (Low.price (tariff hq)) (Low.offset (tariff hq)) := by
  refine ⟨(positiveSlope_continuous _).add ((tariff hq).cont.comp continuous_neg),
    Low.price_deriv _, offset_mem hq, ?_⟩
  intro z x y a b h
  have hn := mul_nonneg (mul_nonneg (Real.exp_pos (-z)).le h.hy.1) (offset_mem hq b).1
  refine (sub_le_self _ hn).trans ?_
  have hx : x ≤ 1.86 := h.hx.2.trans (by norm_num [Pairing.L, chargePlan])
  exact (mul_le_mul hx (offset_mem hq a).2 (offset_mem hq a).1 (by norm_num)).trans
    (by change (1.86:ℝ)*0.776 ≤ z+2; linarith only [h.hz])

theorem shifted_deriv (hq : admissible q) (ξ t : ℝ) :
    HasDerivAt (fun x => Low.price (tariff hq) (x+ξ))
      (1+Low.offset (tariff hq) (t+ξ)) t := by
  simpa only [Function.comp_def, mul_one] using
    (Low.price_deriv (tariff hq) (t+ξ)).comp t ((hasDerivAt_id' t).add_const ξ)

theorem price_profile (hq : admissible q) (ξ : ℝ) :
    Pairing.Profile chargePlan 1 (fun x => Low.price (tariff hq) (x+ξ)) := by
  have hc := controlled hq
  have hd := shifted_deriv hq ξ
  have he (x : ℝ) := (hd x).deriv
  refine ⟨zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simpa only [one_mul, add_sub_add_right_eq_sub] using (hc.secant (add_le_add_left h ξ)).1
  · intro a b h
    simpa only [mul_one, add_sub_add_right_eq_sub] using (hc.secant (add_le_add_left h ξ)).2
  · intro t
    rw [he]
    exact hd t
  · intro z x y a b h
    have hp : Pairing.Pair chargePlan.d z x y (a+ξ) (b+ξ) :=
      ⟨h.hz, h.hx, h.hy, h.gap, add_le_add_left h.move _,
        by rw [add_sub_add_right_eq_sub]; exact h.displacement⟩
    rw [he, he, add_sub_cancel_left, add_sub_cancel_left, one_mul]
    exact hc.2.2.2 hp

theorem Fine.attach {l s : ℝ} {f g : ℝ → ℝ} (ff : Fine l f) (fg : Fine 1 g)
    (hf : Pairing.Profile chargePlan l f) (hg : Pairing.Profile chargePlan 1 g) (hs : 0 ≤ s) :
    Fine (l+s) (fun x => f x+s*g x) := by
  intro z x y a b h
  have he (t : ℝ) := ((hf.diff t).fun_add ((hg.diff t).const_mul s)).deriv
  rw [he, he]
  convert add_le_add (ff h) (mul_le_mul_of_nonneg_left (fg h) hs) using 1 <;> ring

end JointEntropy.Sept
