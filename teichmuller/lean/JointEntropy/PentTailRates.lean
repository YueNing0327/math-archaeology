import JointEntropy.PentTailMaximum

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v w e D u : ℝ}

def rootPrice (L w : ℝ) := 1.2*(√(1/w)-√(1/L))
def logPrice (L w : ℝ) := 0.6*log (L/w)

theorem root_derivative (L : ℝ) (hw : 0 < w) :
    HasDerivAt (rootPrice L) (-0.6*√(1/w)/w) w := by
  have hd := ((hasDerivAt_const w (1:ℝ)).div (hasDerivAt_id' w) hw.ne').sqrt (show 1/w ≠ 0 by positivity)
  have hh := (hd.sub_const (√(1/L))).const_mul 1.2
  unfold rootPrice
  convert hh using 1
  simp only [Pi.div_apply]
  have hm : 0 < √(1/w) := by positivity
  field_simp
  rw [sq_sqrt (by positivity)]; field_simp; ring

theorem log_derivative (hL : 0 < L) (hw : 0 < w) :
    HasDerivAt (logPrice L) (-0.6/w) w := by
  have hd := ((hasDerivAt_const w L).div (hasDerivAt_id' w) hw.ne').log (show L/w ≠ 0 by positivity)
  unfold logPrice
  convert hd.const_mul 0.6 using 1
  simp only [Pi.div_apply]
  field_simp;ring

theorem tail_root (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e)
    (hl : L ≤ 1) (hT : T ∈ Ioc (0:ℝ) 0.08) (hu : u ∈ Icc T L)
    (hz : ∀ w ∈ Icc T L, remainder p t v (2*√(1/L)) 0 ≤ b+w+v*rootPrice L w) :
    remainder p t v (2*√(1/L)) e ≤ b+u+(v+e)*rootPrice L u := by
  refine reduce_tail ht hv he hu (fun w hw => root_derivative L (hT.1.trans_le hw.1)) ?_ hz
  intro w hw y hy h
  have hw₀ := hT.1.trans_le hw.1
  have hL := hw₀.trans_le hw.2
  have h₁ := Real.one_le_sqrt.mpr ((one_le_div hL).mpr hl)
  have h₂ := Real.one_le_sqrt.mpr ((one_le_div hw₀).mpr (hw.2.trans hl))
  unfold rootPrice
  rcases h with rfl|h
  · have hh : 2 ≤ √(1/w) := Real.le_sqrt_of_sq_le ((le_div_iff₀ hw₀).mpr (by linarith only [hT.2]))
    linarith only [hh,h₁,lt_min hy zero_lt_one]
  rcases le_total 1 y with h₃|h₃
  · rw [min_eq_right h₃];linarith only [h₁,h₂]
  rw [min_eq_left h₃]
  let z := √(1/w)
  have hz₀ : 0 < z := by unfold z; positivity
  have hz₂ : z^2 = 1/w := sq_sqrt (by positivity)
  have heq : w*z^2 = 1 := by rw [hz₂,mul_div_cancel₀ _ hw₀.ne']
  rw [← mul_div_assoc,← le_neg_iff_add_nonpos_left,div_le_iff₀ hw₀] at h
  have h₄ : 1 ≤ 0.6*y*z^3 := by
    change y*(-0.6*z) ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z),heq]
  have h₅ : 2.2 ≤ 1.2*z+y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < z^3)
    have h₆ := mul_nonneg (sq_nonneg (z-1.375)) (by positivity : 0 ≤ z^2+11/12*z+121/192)
    linarith only [h₆,h₄]
  unfold z at h₅; linarith only [h₁,h₅]

theorem tail_log (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) (hD : 2 ≤ D)
    (hL : 0.73 ≤ L) (hT : T ∈ Ioc (0:ℝ) 0.08) (hu : u ∈ Icc T L)
    (hz : ∀ w ∈ Icc T L, remainder p t v D 0 ≤ b+w+v*logPrice L w) :
    remainder p t v D e ≤ b+u+(v+e)*logPrice L u := by
  have hL₀ : 0 < L := by linarith
  refine reduce_tail ht hv he hu (fun w hw => log_derivative hL₀ (hT.1.trans_le hw.1)) ?_ hz
  intro w hw y hy h
  have hw₀ := hT.1.trans_le hw.1
  unfold logPrice
  rcases h with rfl|h
  · have hm := log_le_log (by norm_num : (0:ℝ) < 2^3) (show 2^3 ≤ L/w from (le_div_iff₀ hw₀).mpr (by linarith only [hT.2,hL]))
    rw [log_pow] at hm;push_cast at hm
    linarith only [hm,Real.log_two_gt_d9,lt_min hy zero_lt_one,hD]
  rcases le_total 1 y with h₃|h₃
  · rw [min_eq_right h₃];linarith only [hD,log_nonneg ((one_le_div hw₀).mpr hw.2)]
  rw [min_eq_left h₃]
  rw [← mul_div_assoc,← le_neg_iff_add_nonpos_left,div_le_iff₀ hw₀] at h
  have hm := log_le_sub_one_of_pos (show 0 < 2*w/L by positivity)
  rw [log_div (by positivity) hL₀.ne',log_mul (by norm_num) hw₀.ne'] at hm
  have hh : 2*w/L ≤ 5/3*y := (div_le_iff₀ hL₀).mpr (by linarith only [h,mul_le_mul_of_nonneg_left hL hy.le,hy])
  rw [log_div hL₀.ne' hw₀.ne']
  linarith only [hm,hh,Real.log_two_gt_d9,hD]

end JointEntropy.Grid.PentProjection
