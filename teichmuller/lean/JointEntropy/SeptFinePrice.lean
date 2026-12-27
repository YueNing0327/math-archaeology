import JointEntropy.SeptFineBase

/-! seven-next-small.md §1 (2), first bound. The negative slope is a
clipped affine function, so its loss over an interval of length h is at
most h/3.32, even when either endpoint lies beyond a clipping point. -/
open Set
namespace JointEntropy.Sept

variable {q z x y a b m n : ℝ}

private theorem rate_loss (q : ℝ) (h : a ≤ b) :
    rate q (-a) ≤ rate q (-b) + (b-a)/3.32 := by
  have hd : 0 ≤ (b-a)/3.32 := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  unfold rate negativeSlope
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hd)
    (max_le_max (le_of_eq (by ring)) (le_add_of_nonneg_right hd))

private theorem offset_loss (hq : admissible q) (h : a ≤ b) :
    Low.offset (tariff hq) a - Low.offset (tariff hq) b ≤ (b-a)/3.32 := by
  change positiveSlope 1.776 a + rate q (-a) - (positiveSlope 1.776 b + rate q (-b)) ≤ _
  linarith only [positiveSlope_mono 1.776 h, rate_loss q h]

/-- Compare first at the actual old slope m and then at the cap. The
gap and displacement constraints use one and the same slack U-V. -/
private theorem compare_pair (h : Pairing.Pair (1/6) z x y a b)
    (hm : m ∈ Icc (0:ℝ) 0.776) (hn : 0 ≤ n) (hmodel : m-n ≤ (b-a)/3.32) :
    x*m - Real.exp (-z)*y*n ≤ z+drop z := by
  let r := Real.exp (-z)
  let J := 1.86 - V z
  let K := (z+J)/3.32
  let u := max 0 (m-K)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.hz)
  have hV : V z ∈ Icc (0:ℝ) 1.86 := by
    change 1 + 0.86*r ∈ Icc (0:ℝ) 1.86
    constructor <;> linarith only [hr,hr']
  have hj : Pairing.slack (1/6) z ≤ J := by
    unfold Pairing.slack Pairing.L
    change (1+0.6932+1/6-1)*(1-r) ≤ 1.86-(1+0.86*r)
    linarith only [hr']
  have hx : x ≤ 1.86 := h.hx.2.trans (by norm_num [Pairing.L])
  have hxy : x - 1.86 + V z ≤ y := by
    unfold J at hj
    linarith only [hj, h.gap]
  have hd : b-a ≤ z+J := h.displacement.trans (add_le_add le_rfl hj)
  have hk : 0 ≤ K := div_nonneg ((sub_nonneg.mpr h.move).trans hd) (by norm_num)
  have hu : 0 ≤ u := le_max_left _ _
  have hum : u ≤ m := max_le hm.1 (sub_le_self m hk)
  have hun : u ≤ n := by
    have hmn : m-n ≤ K := hmodel.trans (div_le_div_of_nonneg_right hd (by norm_num))
    exact max_le hn (sub_le_comm.mp hmn)
  have hbase : x*m - r*y*n ≤ 1.86*m - r*V z*u := by
    have h₁ := mul_le_mul_of_nonneg_left hun (mul_nonneg hr h.hy.1)
    have h₂ := mul_le_mul_of_nonneg_right hxy (mul_nonneg hr hu)
    have h₃ := mul_le_mul_of_nonneg_right hx
      (sub_nonneg.mpr ((mul_le_of_le_one_left hu hr').trans hum))
    linarith only [h₁,h₂,h₃]
  have hinc : max 0 (0.776-K) ≤ u + (0.776-m) := by
    refine max_le (add_nonneg hu (sub_nonneg.mpr hm.2)) ?_
    linarith only [show m-K ≤ u from le_max_right _ _]
  have hfac : r*V z ≤ 1.86 := (mul_le_of_le_one_left hV.1 hr').trans hV.2
  refine hbase.trans ?_
  rw [drop, show z+1.86-V z = z+J by unfold J; ring]
  change 1.86*m-r*V z*u ≤ z+(1.86*0.776-z-r*V z*max 0 (0.776-K))
  linarith only [mul_le_mul_of_nonneg_left hinc (mul_nonneg hr hV.1),
    mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hm.2)]

theorem offset_fine (hq : admissible q) (h : Pairing.Pair (1/6) z x y a b) :
    x*Low.offset (tariff hq) a - Real.exp (-z)*y*Low.offset (tariff hq) b ≤ z+drop z :=
  compare_pair h (offset_mem hq a) (offset_mem hq b).1 (offset_loss hq h.move)

theorem price_fine (hq : admissible q) (ξ : ℝ) :
    Fine 1 (fun x => Low.price (tariff hq) (x+ξ)) := by
  intro z x y a b h
  have hp : Pairing.Pair (1/6) z x y (a+ξ) (b+ξ) :=
    ⟨h.hz, h.hx, h.hy, h.gap, add_le_add_left h.move _,
      by rw [add_sub_add_right_eq_sub]; exact h.displacement⟩
  rw [(shifted_deriv hq ξ a).deriv, (shifted_deriv hq ξ b).deriv,
    add_sub_cancel_left, add_sub_cancel_left, one_mul]
  exact offset_fine hq hp

end JointEntropy.Sept
