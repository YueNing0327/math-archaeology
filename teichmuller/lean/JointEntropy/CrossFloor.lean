import JointEntropy.CrossDefs

/-! Lower bounds for the minimum-coordinate triangle.  The reached and
remote estimates spend the same pointwise surplus on disjoint regions. -/
namespace JointEntropy.Cross
open Real Set

private theorem three_ratios {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    3 ≤ x/y + y/z + z/x := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log a - log b ≤ a/b - 1 := by
    rw [← log_div ha.ne' hb.ne']
    exact log_le_sub_one_of_pos (div_pos ha hb)
  linarith only [aux hx hy, aux hy hz, aux hz hx]

private theorem two_over_root {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    2/√s ≤ b/s + 1/b := by
  have ht := sqrt_pos_of_pos hs
  calc
    _ ≤ b/(√s)^2 + 1/b := by
      field_simp
      linarith only [sq_nonneg (b - √s)]
    _ = _ := by rw [sq_sqrt hs.le]

/-- High-scalar (4), via t = √s: Q(s) ≥ 3(1-t)² and 1-s ≤ 2(1-t). -/
theorem floor_le_U {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : floorU s ≤ U s := by
  have ht := sqrt_pos_of_pos hs.1
  have ht' : √s ≤ 1 := by simpa using sqrt_le_sqrt hs.2
  have h : 1-s ≤ 2*(1-√s) := by
    linarith only [sq_sqrt hs.1.le, sq_nonneg (1-√s)]
  refine min_le_min le_rfl ?_
  calc
    3*(1-s)^2/4 ≤ 3*(1-√s)^2 := by
      linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hs.2) h 2]
    _ ≤ (√s)^2 + 2/√s - 3 := by
      field_simp
      linarith only [pow_nonneg (sub_nonneg.mpr ht') 3]
    _ = Q s := by rw [sq_sqrt hs.1.le, Q]

theorem floorU_anti {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) : floorU t ≤ floorU s := by
  refine min_le_min le_rfl ?_
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hst 1) 2]

theorem G_nonneg {b s : ℝ} (hb : 0 < b) (hs : s ∈ Ioc (0:ℝ) 1) : 0 ≤ G b s := by
  have h := three_ratios hb hs.1 one_pos
  rw [div_one] at h
  unfold G
  linarith only [h]

theorem G_small {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (h : b ≤ 1/16 ∨ s ≤ 1/64) :
    P-1 ≤ G b s := by
  unfold G P
  rcases h with h|h
  · have hx : 16 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith only [h])
    linarith only [hx, hs, div_pos hb hs]
  · have ht : √s ≤ 1/8 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h]⟩
    have hx : 16 ≤ 2/√s := (le_div_iff₀ (sqrt_pos_of_pos hs)).mpr (by linarith only [ht])
    linarith only [hx, hs, two_over_root hb hs]

/-- For short lines, weight the three-ratio estimate by s and the
two-term estimate by 1-s√s. Their sum has coefficient one on each cost. -/
private theorem reached_short {l s L : ℝ} (hl : 0 < l) (hs : 0 < s) (hL : 0 < L)
    (hs' : s ≤ 1) : s + 2/√s ≤ s/l + L/s + max 1 l/L := by
  have ht := sqrt_pos_of_pos hs
  have ht' : √s ≤ 1 := by simpa using sqrt_le_sqrt hs'
  have hw : 0 ≤ 1-s*√s := sub_nonneg.mpr ((mul_le_of_le_one_right hs.le ht').trans hs')
  have h₁ : 3 ≤ 1/l + √s*(L/s + max 1 l/L) := by
    have h := three_ratios ht (mul_pos ht hl) hL
    have hq : L/√s = √s*(L/s) := by field_simp; rw [sq_sqrt hs.le]
    rw [show √s/(√s*l) = 1/l by field_simp, hq, mul_div_assoc] at h
    linarith only [h, mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right 1 l) hL.le) ht.le]
  have h₂ : 2/√s ≤ L/s + max 1 l/L :=
    (two_over_root hL hs).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left 1 l) hL.le))
  have h₃ : 2/√s - 2*s ≤ (1-s*√s)*(L/s + max 1 l/L) := by
    rw [show 2/√s - 2*s = (1-s*√s)*(2/√s) by field_simp]
    exact mul_le_mul_of_nonneg_left h₂ hw
  have h₄ := mul_le_mul_of_nonneg_left h₁ hs.le
  rw [mul_add, ← mul_div_assoc, mul_one] at h₄
  linarith only [h₃,h₄]

/-- Minimum-coordinate (4): reserve the reciprocal difference only on
the portion reached by a good line. -/
theorem reached {l s L r : ℝ} (hl : 0 < l) (hs : 0 < s) (hr : 0 < r) (hrL : r ≤ L) :
    (if s ≤ 1 then Q s else 0) + (1/r-1/L) ≤ s/l+L/s+max 1 l/r-3 := by
  have hL := hr.trans_le hrL
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr (le_max_left 1 l)) hr hrL
  rw [sub_div, sub_div] at h
  split
  · rename_i hs'
    unfold Q
    linarith only [h, reached_short hl hs hL hs']
  · linarith only [h, three_ratios hs hl hL,
      div_le_div_of_nonneg_right (le_max_right 1 l) hL.le]

/-- Direct affine minorant of (7). For l ≥ 1 and b > 1/2 we use
1/b ≥ 1.4, splitting at the sign change of 0.83l - 1. -/
private theorem remote_large {l s b w : ℝ} (hl : 1 ≤ l) (hs : s ≤ 1)
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hw : 0 ≤ w) (hu : s+w ≤ 2) :
    s + rate b*w ≤ (s+w)/l + (l-1)/b := by
  have hl' : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have reducing (k : ℝ) (hk : k*b ≤ 1) : (l-1)*k ≤ (l-1)/b := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hb.1).mpr hk) (sub_nonneg.mpr hl)
  unfold rate
  split
  · rename_i hx
    refine le_trans ?_ (add_le_add le_rfl (reducing 2 (by linarith only [hx])))
    apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ hl').mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu), sq_nonneg (l-1)]
  · refine le_trans ?_ (add_le_add le_rfl (reducing 1.4 (by linarith only [hb.2])))
    apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ hl').mpr
    rcases le_total (0.83*l) 1 with hx|hx
    · have h : 0 ≤ 1.4*l-s := by linarith only [hl, hs]
      linarith only [mul_nonneg (sub_nonneg.mpr hl) h, mul_nonneg (sub_nonneg.mpr hx) hw]
    · linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx),
        mul_le_mul_of_nonneg_left hs hl'.le, sq_nonneg (280*l-323)]

/-- Minimum-coordinate (7) on a short line, retaining the charge for
the holes counted up to 1. No reciprocal difference is reserved here. -/
theorem remote {l s b w : ℝ} (hl : 0 < l) (hs : s ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hw : 0 ≤ w) (hu : s+w ≤ 2) :
    G b s + rate b*w ≤ (s+w)/l+b/s+max 1 l/b-3 := by
  unfold G
  rcases le_total l 1 with h|h
  · rw [max_eq_left h]
    have ht : rate b ≤ 1 := by unfold rate; split <;> norm_num
    have hm : s+w ≤ (s+w)/l := (le_div_iff₀ hl).mpr
      (mul_le_of_le_one_right (add_nonneg hs.1.le hw) h)
    linarith only [hm, mul_le_mul_of_nonneg_right ht hw]
  · rw [max_eq_right h]
    have hx := remote_large h hs.2 hb hw hu
    rw [sub_div] at hx
    linarith only [hx]

end JointEntropy.Cross
