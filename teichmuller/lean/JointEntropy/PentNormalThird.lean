import JointEntropy.PentNormalAngle
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
private theorem low {r c a : ℝ} (hp : 1 < p) (hu : p ≤ 9.5) (hL : L ∈ Icc (0.5:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 0.5) (hr : 2+2*√(1/L) ≤ r) (hc : 0 ≤ c) (ha : a = 54/L)
    (ht : 0.01 ≤ q → ((over q-c)*(1-q)+r*q)^3 ≤ a*q*q) :
    kernel p q ≤ q*(D₃ (L*q)-D₃ L)+c*(1-q) := by
  have hl : 0 < L := by linarith only [hL.1]
  have hq0 := hq.1
  have hi : q ∈ Icc (0:ℝ) 1 := ⟨hq0.le,by linarith only [hq.2]⟩
  have h := mul_le_mul_of_nonneg_left (cube_bound (mul_pos hl hq0)) hq0.le
  rw [show D₃ L = 2*√(1/L)-2 by rw [D₃,ite_eq_right (by linarith only [hL.1])]]
  suffices H : kernel p q-c*(1-q)+(2+2*√(1/L))*q ≤ 3*q*(2/(L*q))^(1/(3:ℝ)) by
    linarith only [h,H]
  have he : (3*q*(2/(L*q))^(1/(3:ℝ)))^3 = a*q*q := by
    rw [mul_pow,cube (by positivity),ha]; field_simp; ring
  rcases le_total 0.01 q with h1|h1
  · refine le_trans (b := (over q-c)*(1-q)+r*q) ?_ ?_
    · linarith only [kover hp hu hi,mul_le_mul_of_nonneg_right hr hq0.le]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [he]; exact ht h1
  · have hs : √(1/L) ≤ 1.5 := by
      rw [sqrt_le_iff]; exact ⟨by norm_num,(div_le_iff₀ hl).mpr (by linarith only [hL.1])⟩
    refine le_trans (b := 14*q) ?_ ?_
    · linarith only [klip hp hu hi,mul_nonneg hc (sub_nonneg.mpr hi.2),
        mul_le_mul_of_nonneg_right hs hq0.le,hq0]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [he,ha]
    have hl' := le_div_self (by norm_num : (0:ℝ) ≤ 54) hl hL.2
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg q),
      mul_le_mul_of_nonneg_right hl' (sq_nonneg q),sq_nonneg q]

private theorem high {c : ℝ} (hp : 1 < p) (hu : p ≤ 9.5) (hL : L ∈ Icc (0.5:ℝ) 1)
    (hq : q ∈ Ioc (0.5:ℝ) 1)
    (hc : 0 ≤ c) (hh : L ≤ 3/4 ∨ 0.18 ≤ c ∨ 2/3 ≤ q) :
    kernel p q ≤ q*(D₃ (L*q)-D₃ L)+c*(1-q) := by
  have hl : 0 < L := by linarith only [hL.1]
  have hq0 : 0 < q := by linarith only [hq.1]
  have hs : 0.7 ≤ √q := (le_sqrt' (by norm_num)).mpr (by linarith only [hq.1])
  have hu' : 1 ≤ √(1/L) := (le_sqrt' zero_lt_one).mpr (by rw [one_pow];exact (one_le_div hl).mpr hL.2)
  have h : (17/19-c)*(1+√q) ≤ 2*√(1/L)*√q := by
    rcases hh with h|h|h
    · have hl' : 1.1 ≤ √(1/L) := (le_sqrt' (by norm_num)).mpr
        ((le_div_iff₀ hl).mpr (by linarith only [h]))
      linarith only [hs,mul_le_mul_of_nonneg_right hl' (sqrt_nonneg q),hc,mul_nonneg hc (sqrt_nonneg q)]
    · linarith only [hs,mul_le_mul_of_nonneg_right hu' (sqrt_nonneg q),h,
        mul_le_mul_of_nonneg_right h (sqrt_nonneg q)]
    · have ht : 17/21 ≤ √q := (le_sqrt' (by norm_num)).mpr (by linarith only [h])
      linarith only [ht,mul_le_mul_of_nonneg_right hu' (sqrt_nonneg q),hc,mul_nonneg hc (sqrt_nonneg q)]
  have he : q*√(1/(L*q)) = √(1/L)*√q := by
    rw [div_mul_eq_div_div,sqrt_div (by positivity),← sq_sqrt hq0.le]
    field_simp
    rw [sq_sqrt (by positivity),sq_sqrt hq0.le]
  rw [D₃,ite_eq_right (by linarith only [mul_le_mul_of_nonneg_right hL.1 hq0.le,hq.1]),
    D₃,ite_eq_right (by linarith only [hL.1])]
  have hg := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (sqrt_le_one.mpr hq.2))
  linarith only [hg,he,kmax hp hu ⟨hq0.le,hq.2⟩,sq_sqrt hq0.le,
    congrArg (fun t => √(1/L)*t) (sq_sqrt hq0.le),congrArg (fun t => c*t) (sq_sqrt hq0.le)]

theorem angle3 (hp : 1 < p) (hu : p ≤ 9.5) (hL : L ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) :
    kernel p q ≤ q*(D₃ (L*q)-D₃ L)+slack L*(1-q) := by
  have liftR {R c : ℝ} (h : L ≤ R) (hr : R ≤ 1)
      (ht : kernel p q ≤ q*(D₃ (R*q)-D₃ R)+c*(1-q)) :
      kernel p q ≤ q*(D₃ (L*q)-D₃ L)+c*(1-q) :=
    ht.trans (add_le_add (mul_le_mul_of_nonneg_left (diff3 hL.1 h hr hq) hq.1.le) le_rfl)
  unfold slack
  split_ifs with h1 h2
  · apply liftR (R := 0.5) (by linarith only [h1]) (by norm_num)
    rcases le_or_gt q 0.5 with h|h
    · apply low (r := 4.829) (a := 108) hp hu (by norm_num) ⟨hq.1,h⟩ _ (by norm_num) (by norm_num)
      · exact fun ht => (angle_boxes ⟨ht,h⟩).2.1
      · have ht : √(1/(0.5:ℝ)) ≤ (4.829-2)/2 := by rw [sqrt_le_iff];norm_num
        linarith only [ht]
    · exact high hp hu (by norm_num) ⟨h,hq.2⟩ (by norm_num) (Or.inl (by norm_num))
  · apply liftR (R := 0.75) (by linarith only [h2]) (by norm_num)
    rcases le_or_gt q 0.5 with h|h
    · apply low (r := 4.310) (a := 72) hp hu (by norm_num) ⟨hq.1,h⟩ _ (by norm_num) (by norm_num)
      · exact fun ht => (angle_boxes ⟨ht,h⟩).2.2.1
      · have ht : √(1/(0.75:ℝ)) ≤ (4.310-2)/2 := by rw [sqrt_le_iff];norm_num
        linarith only [ht]
    · exact high hp hu (by norm_num) ⟨h,hq.2⟩ (by norm_num) (Or.inl (by norm_num))
  · apply liftR (R := 1) (hL.2) (by norm_num)
    rcases le_or_gt q 0.5 with h|h
    · apply low (r := 4) (a := 54) hp hu (by norm_num) ⟨hq.1,h⟩ _ (by norm_num) (by norm_num)
      · exact fun ht => (angle_boxes ⟨ht,h⟩).2.2.2
      · have ht : √(1/(1:ℝ)) ≤ (4-2)/2 := by rw [sqrt_le_iff];norm_num
        linarith only [ht]
    · exact high hp hu (by norm_num) ⟨h,hq.2⟩ (by norm_num) (Or.inr (Or.inl le_rfl))

theorem no_excess (hp : 1 < p) (hu : p ≤ 9.5) (hL : L ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Icc (2/3:ℝ) 1) : kernel p q ≤ q*(D₃ (L*q)-D₃ L) := by
  have ht := high (L := 1) (c := 0) hp hu (by norm_num)
    (show q ∈ Ioc (0.5:ℝ) 1 from ⟨by linarith only [hq.1],hq.2⟩) le_rfl (Or.inr (Or.inr hq.1))
  rw [zero_mul,add_zero] at ht
  have hq0 : 0 < q := by linarith only [hq.1]
  exact ht.trans (mul_le_mul_of_nonneg_left (diff3 hL.1 hL.2 le_rfl ⟨hq0,hq.2⟩) hq0.le)

end JointEntropy.Grid.Pent
