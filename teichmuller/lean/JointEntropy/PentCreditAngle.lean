import JointEntropy.PentCreditBase
import JointEntropy.GridShares
import JointEntropy.GridInvoiceSplit
import JointEntropy.GridLoss

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
structure Range (p : ℝ) : Prop where
  lo : 9.410 ≤ p
  hi : p ≤ 9.411
theorem Range.one (r : Range p) : 1 < p := by linarith only [r.lo]
theorem Range.g (r : Range p) : gamma p ∈ Icc (0.89:ℝ) 0.894 := by
  have hp := zero_lt_one.trans r.one
  have hl : 1/p ≤ 0.11 := (div_le_iff₀ hp).2 (by linarith only [r.lo])
  have hu : 0.106 ≤ 1/p := (le_div_iff₀ hp).2 (by linarith only [r.hi])
  unfold gamma; constructor <;> linarith only [hl,hu]
def factor (p z : ℝ) := (1+0.7*z)*disc p z
theorem factor_low (r : Range p) (hz : 0 ≤ z) : 1-0.2*z ≤ factor p z := by
  have hx : 0 < 1+z := by linarith
  rw [factor,disc,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  rcases le_total 0 (1-0.2*z) with h|h
  · have he := rpow_one_add_le_one_add_mul_self (neg_one_lt_zero.le.trans hz) (gamma_pos r.one).le
      (show gamma p ≤ 1 by linarith only [r.g.2])
    have hi : (1+z)^gamma p ≤ 1+0.9*z := he.trans (by nlinarith only [mul_le_mul_of_nonneg_right r.g.2 hz,hz])
    exact (mul_le_mul_of_nonneg_left hi h).trans (by nlinarith only [sq_nonneg z])
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hx.le _)).trans (by positivity)
theorem factor_mid (r : Range p) (hz : 0 ≤ z) : 0.87 ≤ factor p z := by
  have hx : 0 < 1+z := by linarith
  rw [factor,disc,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  have h4 : (4:ℝ)^(9/10:ℝ) ≤ 7/2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num),show (9/10:ℝ)*(10:ℕ) = (9:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ (1+z)/4-1 by linarith) (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  rw [add_sub_cancel] at he
  have hi := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hz : 1 ≤ 1+z)
    (show gamma p ≤ 9/10 by linarith only [r.g.2])
  have hh := mul_le_mul h4 he (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by norm_num) (by positivity),show 4*((1+z)/4) = 1+z by ring] at hh
  have ht := hi.trans hh
  linarith only [ht,hz]
theorem factor_high (r : Range p) (ht : 0 ≤ t) : 0.7*t ≤ factor p (t^p) := by
  have hp := zero_lt_one.trans r.one
  have hz := Real.rpow_nonneg ht p
  have hx : 0 < 1+t^p := by positivity
  have hi := Real.rpow_le_rpow hz (le_add_of_nonneg_left zero_le_one : t^p ≤ 1+t^p) (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul ht,mul_one_div_cancel hp.ne', Real.rpow_one] at hi
  have he : 1/p = 1 + -gamma p := by unfold gamma; ring
  rw [he,Real.rpow_add hx,Real.rpow_one] at hi
  unfold factor disc
  linarith only [hi,Real.rpow_nonneg hx.le (-gamma p)]
def sec (p z : ℝ) := ((1+z)^gamma p-1)/z
theorem sec_anti (r : Range p) : AntitoneOn (sec p) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx; change 0 < y at hy
  have hγ := gamma_pos r.one
  have h := (Real.concaveOn_rpow hγ.le (show gamma p ≤ 1 by linarith only [r.g.2])).neg.secant_mono
    (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith : (0:ℝ) ≤ 1+x))
    (mem_Ici.mpr (by linarith : (0:ℝ) ≤ 1+y)) (by linarith) (by linarith) (by linarith)
  simp only [Pi.neg_apply,Real.one_rpow,add_sub_cancel_left,neg_sub_neg] at h
  unfold sec; rw [← neg_sub _ 1,neg_div,← neg_sub _ 1,neg_div] at h
  exact neg_le_neg_iff.mp h
def mult (p a z : ℝ) := ((1+z)/(1+(z+a)))^gamma p
theorem mult_mono (r : Range p) (ha : 0 ≤ a) : MonotoneOn (mult p a) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx; change 0 < y at hy
  apply Real.rpow_le_rpow (by positivity) _ (gamma_pos r.one).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hxy ha]
theorem compare (r : Range p) (ha : 0 ≤ a) : ∃ m : ℝ, 0 ≤ m ∧ ∀ z : ℝ, 0 < z →
    z/(z+a)*(1-disc p (z+a)) - 0.7*(z*disc p (z+a)) ≤ m*(1-factor p z) := by
  let S := insert (0:ℝ) (mult p a '' {z | 0 < z ∧ 0.7 ≤ sec p z})
  have hn : (0:ℝ) ∈ S := mem_insert _ _
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro y (rfl|⟨z,⟨hz,_⟩,rfl⟩)
    · norm_num
    · exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) (gamma_pos r.one).le
  refine ⟨sSup S,le_csSup hb hn,?_⟩
  intro z hz
  have hz1 : 0 < 1+z := by positivity
  have ha1 : 0 < 1+(z+a) := by positivity
  have hm : 0 ≤ mult p a z := Real.rpow_nonneg (by positivity) _
  have hza := sec_anti r hz (show 0 < z+a by positivity) (le_add_of_nonneg_right ha)
  have hi : mult p a z * (sec p (z+a)-0.7) ≤ sSup S * (sec p z-0.7) := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hza 0.7) hm).trans ?_
    rcases le_or_gt 0.7 (sec p z) with h|h
    · exact mul_le_mul_of_nonneg_right (le_csSup hb (mem_insert_of_mem _ ⟨z,⟨hz,h⟩,rfl⟩)) (sub_nonneg.mpr h)
    · apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr h.le)
      apply csSup_le ⟨0,hn⟩
      rintro y (rfl|⟨x,⟨hx,hs⟩,rfl⟩)
      · exact hm
      · exact mult_mono r ha hx hz (le_of_not_gt fun hzx => h.not_ge (hs.trans (sec_anti r hz hx hzx.le)))
  have hdisc : mult p a z * disc p z = disc p (z+a) := by
    rw [mult,disc,disc,Real.div_rpow hz1.le ha1.le,Real.rpow_neg hz1.le,Real.rpow_neg ha1.le]
    have h0 := (Real.rpow_pos_of_pos hz1 (gamma p)).ne'
    field_simp
  have hpow (x : ℝ) (hx : 0 < x) : x*disc p x*sec p x = 1-disc p x := by
    have h1 : 0 < 1+x := by positivity
    have h0 := (Real.rpow_pos_of_pos h1 (gamma p)).ne'
    rw [disc,Real.rpow_neg h1.le,sec]; field_simp
  have hleft : z/(z+a)*(1-disc p (z+a)) = z*disc p (z+a)*sec p (z+a) := by
    rw [← hpow (z+a) (by positivity)]
    field_simp
  have hd : 0 ≤ disc p z := Real.rpow_nonneg hz1.le _
  rw [hleft,← hdisc,factor]
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg hz.le hd),
    congrArg (sSup S * ·) (hpow z hz)]
end JointEntropy.PentCredit
