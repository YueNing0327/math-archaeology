import JointEntropy.PentNormalDiff
import JointEntropy.PentNormalCheck
noncomputable section
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
def slack (L : ℝ) := if L ≤ 1/2 then 0 else if L ≤ 3/4 then (0.1:ℝ) else 0.18
theorem slack_nonneg (L : ℝ) : 0 ≤ slack L := by unfold slack; split_ifs <;> norm_num

theorem kmax (hp : 1 < p) (hu : p ≤ 9.5) (hq : q ∈ Icc (0:ℝ) 1) :
    kernel p q ≤ 17/19*(1-q) := by
  have ht := sub_nonneg.mpr hq.2
  have h := kernel_mono hp hu hq
  refine h.trans ?_
  unfold kernel
  rw [show (1-1/9.5:ℝ) = 17/19 by norm_num]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (rpow_nonneg ht _))

theorem klip (hp : 1 < p) (hu : p ≤ 9.5) (hq : q ∈ Icc (0:ℝ) 1) :
    kernel p q ≤ 8.5*q := by
  have he := one_add_mul_self_le_rpow_one_add (neg_le_neg hq.2) (by norm_num : (1:ℝ) ≤ 9.5)
  rw [← sub_eq_add_neg] at he
  refine (kernel_mono hp hu hq).trans ?_
  unfold kernel
  refine (mul_le_mul_of_nonneg_left (show 1-(1-q)^(9.5:ℝ) ≤ 9.5*q by linarith only [he])
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hq.2))).trans ?_
  linarith only [sq_nonneg q]

theorem kover (hp : 1 < p) (hu : p ≤ 9.5) (hq : q ∈ Icc (0:ℝ) 1) :
    kernel p q ≤ over q*(1-q) := by
  have hx := sub_nonneg.mpr hq.2
  have ha := rpow_one_add_le_one_add_mul_self (neg_le_neg hq.2)
    (by norm_num : (0:ℝ) ≤ 0.5) (by norm_num)
  rw [← sub_eq_add_neg] at ha
  have he : (1-q)^(9.5:ℝ)*(1-q)^(0.5:ℝ) = (1-q)^10 := by
    rw [← Real.rpow_add' hx (by norm_num),show (9.5:ℝ)+0.5=10 by norm_num]; norm_num
  refine (kernel_mono hp hu hq).trans ?_
  rw [kernel,over,show (1-1/9.5:ℝ) = 17/19 by norm_num,mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
    (by norm_num)) hx
  rw [div_le_iff₀ (by linarith only [hq.2] : 0 < 2-q),← he]
  linarith only [mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hx 9.5)]

theorem angle2 (hp : 1 < p) (hu : p ≤ 9.5) (hL : L ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) : kernel p q ≤ q*(D₂ (L*q)-D₂ L) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D₂_diff hL.1 hL.2 le_rfl hq) hq.1.le)
  have h := hq.1
  have ht : q ∈ Icc (0:ℝ) 1 := ⟨h.le,hq.2⟩
  rw [one_mul,show D₂ 1=0 by norm_num [D₂],sub_zero,D₂]
  split
  · rename_i hx
    rw [mul_sub,mul_comm q 3,le_sub_iff_add_le,mul_left_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),show 2^2*(q^2*(2/q)) = 8*q by field_simp; ring]
    rcases le_total q 0.01 with hq'|hq'
    · have h1 := klip hp hu ht
      have hk : 0 ≤ kernel p q := by
        have hp0 := zero_lt_one.trans hp
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
          (sub_nonneg.mpr hq.2)) (sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hq.2)
          (sub_le_self _ h.le) hp0.le))
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_left h1 (3*q)) 2).trans
        (by linarith only [mul_le_mul_of_nonneg_right hq' h.le,h])
    · have hb := (angle_boxes (x := q) ⟨hq',by linarith only [hx]⟩).1
      have h1 := kover hp hu ht
      have hk : 0 ≤ kernel p q := by
        have hp0 := zero_lt_one.trans hp
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
          (sub_nonneg.mpr hq.2)) (sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hq.2)
          (sub_le_self _ h.le) hp0.le))
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_left h1 (3*q)) 2).trans hb
  · rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one]
    linarith only [kmax hp hu ht,hq.2]

end JointEntropy.Grid.Pent
