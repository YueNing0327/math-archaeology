import JointEntropy.FiveJump
import JointEntropy.IntervalOps

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

def M (f j : ℝ) := max f j + Real.sqrt ((max f j)^2 + 2.92*(min f j)^2)
def Paid (γ h w q j β B : ℝ) : Prop :=
  q*B ≤ 0.032*w*j ∨ (M (β*q) j ≤ 1 ∧ q*B ≤ h/γ*dualGain γ (M (β*q) j) + 0.032*w*j)
def Q (h w : ℝ) :=
  let t := min h 1
  let m := min t w
  let s := 0.5 - 0.52*t^2 + 0.152*t^7
  let c := if w ≤ 1 then 0.5 - 1.041/6*w^2 + 0.0171*w^7 else 1.061/(3*w) - 0.009/w^9
  if w = 0 then s else min s (c - (0.342 - 0.152*m^5)*m^3/w)
def P (h w : ℝ) :=
  let m := min (min h 0.65) (0.65*w)
  let s := 1 - 0.98*min h 0.5
  let c := if w ≤ 1 then 1 - 0.509*w + 0.0163*w^7 else 0.514/w
  if w = 0 then s else min s (c - 0.53*m^2/w)
structure Envelope (h w q j u γ : ℝ) : Prop where
  hp : 0 < h
  wp : 0 < w
  qp : 0 < q
  jp : 0 < j
  angle : u ∈ Icc (0:ℝ) 1
  exponent : γ ∈ Icc (0.873:ℝ) 0.894
  small : h ≤ 0.53 → u < 0.79
  front : ∀ l a : ℝ, 0 ≤ l → l ≤ h → 0 ≤ a → a ≤ w → q ≤ Q l a ∧ u*q ≤ h/γ*P l a
  jump : ∀ l b : ℝ, 0 ≤ l → l ≤ h → w ≤ b → j ≤ Q (l/b) (1/b)

def rad (a b : ℝ) := Real.sqrt (a^2 + 2.92*b^2)
def side (a b : ℝ) := a + rad a b
variable {a b c d f j γ X τ A : ℝ}
theorem rad_sq (a b : ℝ) : rad a b ^ 2 = a^2 + 2.92*b^2 := Real.sq_sqrt (by positivity)
theorem rad_nn (a b : ℝ) : 0 ≤ rad a b := Real.sqrt_nonneg _
theorem rad_triangle (a b c d : ℝ) : rad (a+c) (b+d) ≤ rad a b + rad c d := by
  have ht : a*c + 2.92*b*d ≤ rad a b * rad c d := by
    apply le_of_sq_le_sq _ (mul_nonneg (rad_nn _ _) (rad_nn _ _))
    rw [mul_pow, rad_sq, rad_sq]
    nlinarith only [sq_nonneg (a*d-b*c)]
  apply le_of_sq_le_sq _ (add_nonneg (rad_nn _ _) (rad_nn _ _))
  rw [rad_sq, add_sq (rad a b), rad_sq, rad_sq]
  nlinarith only [ht]
theorem rad_smul (ha : 0 ≤ a) (b c : ℝ) : rad (a*b) (a*c) = a * rad b c := by
  apply (sq_eq_sq₀ (rad_nn _ _) (mul_nonneg ha (rad_nn _ _))).mp
  rw [rad_sq, mul_pow a (rad b c), rad_sq]; ring
theorem side_order (_ha : 0 ≤ a) (hab : a ≤ b) : side a b ≤ side b a := by
  have ht := rad_triangle a b b a
  rw [add_comm b a] at ht
  have hs : 1.92*(a+b) ≤ rad (a+b) (a+b) := by
    apply le_of_sq_le_sq _ (rad_nn _ _)
    rw [rad_sq]; nlinarith only [sq_nonneg (a+b)]
  have h := mul_le_mul_of_nonneg_left (hs.trans ht) (sub_nonneg.mpr hab)
  have ht0 : 0 ≤ rad a b + rad b a := add_nonneg (rad_nn _ _) (rad_nn _ _)
  rcases ht0.eq_or_lt with he|hl
  · unfold side; linarith only [he, hab, rad_nn a b, rad_nn b a]
  unfold side
  apply le_of_mul_le_mul_right _ hl
  nlinarith only [h,rad_sq a b,rad_sq b a]
theorem M_max (ha : 0 ≤ a) (hb : 0 ≤ b) : M a b = max (side a b) (side b a) := by
  rcases le_total a b with h|h
  · rw [M,max_eq_right h,min_eq_left h,max_eq_right (side_order ha h)]; rfl
  · rw [M,max_eq_left h,min_eq_right h,max_eq_left (side_order hb h)]; rfl
theorem M_nn (ha : 0 ≤ a) (b : ℝ) : 0 ≤ M a b :=
  add_nonneg (ha.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
theorem M_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) (hd : b ≤ d) : M a b ≤ M c d := by
  have h := max_le_max hc hd
  exact add_le_add h (Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (ha.trans (le_max_left _ _)) h _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min ha hb) (min_le_min hc hd) _) (by norm_num))))
end JointEntropy.PentCredit
