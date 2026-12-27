import JointEntropy.CrossDefs
import JointEntropy.CrossHeight
import JointEntropy.CrossFloor
import JointEntropy.CrossOmega

/-! high-scalar.md §§2–3. Small parameters are discharged algebraically.
The d interpolation uses convexity of the squared positive part and does
not differentiate at its switch. -/
open Set
namespace JointEntropy.Cross

variable {b s a d : ℝ}

private theorem rate_cases (b : ℝ) : rate b = 1 ∨ rate b = 0.83 := by
  unfold rate
  split <;> simp

private theorem t_upper {l h x : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    (hh : h ∈ Icc 0 l) (hx : x ∈ Icc (-b) 1) :
    T l h x ≤ h + b^2/4 := by
  let u := h/l
  have hu : 0 ≤ u := div_nonneg hh.1 hl.1.le
  have hu' : u ≤ 1 := (div_le_one hl.1).mpr hh.2
  have he : l*u = h := mul_div_cancel₀ _ hl.1.ne'
  have hL : 0 ≤ l/4 := div_nonneg hl.1.le (by norm_num)
  change x*h+l/4*(max 0 (u-x))^2 ≤ _
  rcases le_total 0 x with h₀|h₀
  · have h₁ : max 0 (u-x) ≤ u := max_le hu (sub_le_self _ h₀)
    have h₂ : max 0 (u-x) ≤ 1-x := max_le (sub_nonneg.mpr hx.2) (sub_le_sub hu' le_rfl)
    have hq : (max 0 (u-x))^2 ≤ u*(1-x) := by
      rw [sq]
      exact mul_le_mul h₁ h₂ (le_max_left _ _) hu
    have hm := mul_le_mul_of_nonneg_left hq hL
    rw [show l/4*(u*(1-x)) = h/4*(1-x) by rw [← he]; ring] at hm
    linarith only [hm, mul_nonneg hh.1 (sub_nonneg.mpr hx.2), sq_nonneg b]
  · rw [max_eq_right (sub_nonneg.mpr (h₀.trans hu))]
    have hq : (u+x)^2 ≤ u+b^2 := by
      have hxx := pow_le_pow_left₀ (neg_nonneg.mpr h₀) (neg_le.mp hx.1) 2
      linarith only [hxx, mul_nonpos_of_nonneg_of_nonpos hu h₀, mul_le_of_le_one_right hu hu']
    have hm := mul_le_mul_of_nonneg_left hq hL
    rw [← he]
    linarith only [hm, mul_le_of_le_one_left (sq_nonneg b) hl.2, mul_nonneg hl.1.le hu]

theorem small (hb : b ∈ Ioc (0:ℝ) 0.71) (hs : s ∈ Ioc (0:ℝ) 1)
    (ha : a ∈ Icc 0 s) (hd : d ∈ Icc 0 b) (ht : b ≤ 1/16 ∨ s ≤ 1/64) :
    bill (rate b) b s a d ≤ 0.85*b := by
  have hr : rate b ∈ Ioc (0:ℝ) 1 := by rcases rate_cases b with h|h <;> rw [h] <;> norm_num
  obtain ⟨h0,h₁,h₂⟩ := h_basic (a := a) (rate_cases b) ⟨ha.1,ha.2.trans hs.2⟩
  have hx : 1-s-d ∈ Icc (-b) 1 :=
    ⟨by linarith only [hs.2,hd.2], by linarith only [hs.1,hd.1]⟩
  have hT := t_upper hr ⟨h0,h₁⟩ hx
  have hG := mul_le_mul_of_nonneg_left (G_small hb.1 hs.1 ht) ha.1
  have hU : 0 ≤ U s := le_trans (by unfold floorU; positivity) (floor_le_U hs)
  have hw : ω P s ≤ γ := by
    rw [ω,show 1-1/P = γ by norm_num [P,γ]]
    exact mul_le_of_le_one_right (by norm_num [γ]) (sub_le_self _ (Real.rpow_nonneg
      (sub_nonneg.mpr hs.2) _))
  have hc : d*(ω P s-0.30-rate b*a) ≤ b*(γ-0.30) :=
    (mul_le_mul_of_nonneg_left (show ω P s-0.30-rate b*a ≤ γ-0.30 by
      linarith only [hw,mul_nonneg hr.1.le ha.1]) hd.1).trans
      (mul_le_mul_of_nonneg_right hd.2 (by norm_num [γ]))
  unfold γ at hc
  unfold bill
  linarith only [hT,h₂,hG,mul_nonneg (sub_nonneg.mpr ha.2) hU,
    hc,mul_le_mul_of_nonneg_right hb.2 hb.1.le,hb.1]

/-- Homogeneous Jensen inequality for the squared positive part. -/
private theorem positive_sq (hb : 0 < b) (hd : d ∈ Icc 0 b) (y : ℝ) :
    b*(max 0 (y+d))^2 ≤ (b-d)*(max 0 y)^2+d*(max 0 (y+b))^2 := by
  have hl := sub_nonneg.mpr hd.2
  have he : b*max 0 (y+d) ≤ (b-d)*max 0 y+d*max 0 (y+b) := by
    rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
    refine max_le (add_nonneg (mul_nonneg hl (le_max_left _ _))
      (mul_nonneg hd.1 (le_max_left _ _))) ?_
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 y) hl,
      mul_le_mul_of_nonneg_left (le_max_right 0 (y+b)) hd.1]
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith only [pow_le_pow_left₀ (mul_nonneg hb.le (le_max_left _ _)) he 2,
    mul_nonneg (mul_nonneg hl hd.1) (sq_nonneg (max 0 y-max 0 (y+b)))]

theorem bill_ends (hb : b ∈ Ioc (0:ℝ) 0.71) (hd : d ∈ Icc 0 b)
    (h0 : bill (rate b) b s a 0 ≤ 0.85*b) (h1 : bill (rate b) b s a b ≤ 0.85*b) :
    bill (rate b) b s a d ≤ 0.85*b := by
  have hr : 0 ≤ rate b := by unfold rate; split <;> norm_num
  have hJ := mul_le_mul_of_nonneg_left
    (positive_sq hb.1 hd (H (rate b) a / rate b - (1-s))) hr
  have he (x : ℝ) : H (rate b) a/rate b-(1-s-x) = H (rate b) a/rate b-(1-s)+x := by ring
  apply (mul_le_mul_iff_right₀ hb.1).mp
  unfold bill T at h0 h1 ⊢
  rw [sub_zero] at h0
  rw [he] at h1 ⊢
  linarith only [hJ,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hd.2),
    mul_le_mul_of_nonneg_left h1 hd.1]

end JointEntropy.Cross
