import JointEntropy.CrossBoxDefs
import JointEntropy.CrossOmega
import JointEntropy.CrossFloor
import JointEntropy.CrossHeight

/-! high-scalar.md §3. The right side of the enclosing box fixes only
the slope of the chord. The actual width b stays in the affine term
and in the reciprocal penalty throughout the comparison. -/

open Set
namespace JointEntropy.Cross

variable {s a b j l B R u v x y e : ℝ}

/-- Select a majorizing line for the positive-part square. -/
private theorem choose_chord (hj : 0 ≤ j) (hl : 0 < l) (hb : b ≤ R)
    (hs : s ≤ v) (hh : H l a ≤ topH l y) :
    ∃ e : ℝ, (e = 0 ∨ e = chord j l R v (topH l y)) ∧ 0 ≤ e ∧
      l/4 * (max 0 (H l a/l-(1-s-j*b)))^2 ≤ e * (l*(s+j*b-1) + H l a) := by
  let w := H l a/l-(1-s-j*b)
  have hu : w ≤ v+j*R+topH l y/l-1 := by
    unfold w
    linarith only [hs, mul_le_mul_of_nonneg_left hb hj, div_le_div_of_nonneg_right hh hl.le]
  rcases le_total w 0 with h | h
  · refine ⟨0, Or.inl rfl, le_rfl, ?_⟩
    rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  let e := chord j l R v (topH l y)
  have he : w/4 ≤ e := div_le_div_of_nonneg_right
    (hu.trans (le_max_right _ _)) (by norm_num)
  have heq : l*(s+j*b-1)+H l a = l*w := by
    unfold w
    rw [mul_sub l (H l a/l), mul_div_cancel₀ _ hl.ne']
    ring
  refine ⟨e, Or.inr rfl, (div_nonneg h (by norm_num)).trans he, ?_⟩
  rw [heq, max_eq_right h]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (mul_nonneg hl.le h))

/-- Split the coefficient of H into a nonnegative and a nonpositive
part. This does not require 1-s-j*b to have a fixed sign on a box. -/
private theorem line_compare (hj : 0 ≤ j) (hl : 0 < l) (hb : 0 < b)
    (hs0 : 0 < s) (ha0 : 0 ≤ a) (has : a ≤ s) (hs : s ∈ Icc u v)
    (ha : a ∈ Icc x y) (hu : u ≤ 1) (hv : v ≤ 1) (hx : 0 ≤ x)
    (hH0 : 0 ≤ H l a) (hH : floorH l x ≤ H l a ∧ H l a ≤ topH l y)
    (hU : floorU v ≤ U s) (he : 0 ≤ e)
    (hch : l/4 * (max 0 (H l a/l-(1-s-j*b)))^2 ≤ e * (l*(s+j*b-1) + H l a))
    (hbox : lineC l u v (topH l y) e y ≤ x/b + lineR j l v (floorH l x) e x*b) :
    bill l b s a (j*b) ≤ 0.85*b := by
  have h₁ := mul_le_mul (sub_le_sub_left hs.1 1) hH.2 hH0 (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul (sub_le_sub_left hs.1 3) ha.2 ha0 (by linarith only [hu])
  have h₃ : x/b ≤ a*(1/b) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right ha.1 hb.le
  have h₄ : x/v*b ≤ a*(b/s) := by
    have h := (div_le_div_of_nonneg_left hx hs0 hs.2).trans
      (div_le_div_of_nonneg_right ha.1 hs0.le)
    exact (mul_le_mul_of_nonneg_right h hb.le).trans_eq (by ring)
  have h₅ : max 0 (u-y)*floorU v ≤ (s-a)*U s := by
    have hf : 0 ≤ floorU v := le_min (by norm_num) (by positivity)
    exact mul_le_mul (max_le (sub_nonneg.mpr has) (sub_le_sub hs.1 ha.2))
      hU hf (sub_nonneg.mpr has)
  have h₆ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hs.2 (le_refl (1:ℝ))) hl.le) hH.2) he
  have hω := (omega_mono hs0.le hs.2 hv).trans (omega_bounds ⟨hs0.le.trans hs.2,hv⟩).2
  have h₇ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add
      (sub_le_sub (add_le_add_left hH.1 0.30) hω)
      (mul_le_mul_of_nonneg_left ha.1 hl.le)) hj) hb.le
  unfold lineC lineR at hbox
  unfold bill T G
  linarith only [hbox, hch, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem estimate (h : Checked j l B R) (hj : j=0 ∨ j=1) (hl : l=1 ∨ l=0.83)
    (hb : 0 < b) (hr : b ∈ Icc B R) (hs : s ∈ Icc (1/64:ℝ) 1) (ha : a ∈ Icc 0 s) :
    bill l b s a (j*b) ≤ 0.85*b := by
  obtain ⟨u,v,x,y,hs',ha',hu,hv,hx,hy,hok⟩ := h hs ha
  have hj0 : 0 ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hl0 : 0 < l := by rcases hl with rfl | rfl <;> norm_num
  have hs0 : 0 < s := (by norm_num : (0:ℝ) < 1/64).trans_le hs.1
  have hH := h_bounds hl hx ha' hy
  have hH0 := (h_basic hl (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1, ha.2.trans hs.2⟩)).1
  have hU := (floorU_anti hs'.2 hv).trans (floor_le_U ⟨hs0,hs.2⟩)
  obtain ⟨e, he, he0, hch⟩ := choose_chord hj0 hl0 hr.2 hs'.2 hH.2
  exact line_compare hj0 hl0 hb hs0 ha.1 ha.2 hs' ha' hu.2 hv hx hH0 hH hU he0 hch
    (hok b hr e he)

end JointEntropy.Cross

