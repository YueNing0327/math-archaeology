import JointEntropy.HexWindow
import JointEntropy.GoodRow

/-! Six-large §4.2. The two width windows are verified analytically.
In each the clipped logarithmic peak is the right endpoint. Only the
first window needs a separate check of the two affine credits. -/
open Set
namespace JointEntropy.Hex

variable {a D s : ℝ}

private theorem crest_at_right {k g l r : ℝ} (_ha : 0.94 ≤ a)
    (hk : 2*k < 2.0472*(1+a)) (hg : g < D) (hl : l ≤ r)
    (hsg : r*((2.0472*(1+a)-2*k)*(D-g)) ≤ 2*k*(a+g)) :
    crest 2.0472 a D g k l r = r := by
  have hd := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hg)
  rw [crest, ite_eq_right hk.not_ge, peak, ite_eq_right hg.not_ge,
    min_eq_left ((le_div_iff₀ hd).mpr hsg), max_eq_right hl]

private theorem half_log (ha : 0.94 ≤ a) (hD : 0.998 ≤ D) :
    demand 2.0472 a (D*(1/2)) ≤ 2*0.865*Real.log 2 := by
  have ha0 : 0 < a := by linarith only [ha]
  refine (demand_mono_q (by norm_num) ha0 (by norm_num : (0:ℝ) ≤ 0.499)
    (by linarith only [hD] : 0.499 ≤ D*(1/2))).trans ?_
  refine (demand_mono_a (by norm_num) (by norm_num) ha (by norm_num)).trans ?_
  have he := Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < ((1+0.94)/(0.94+0.499))/(4/3))
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num : (4:ℝ) ≠ 0)
    (by norm_num : (3:ℝ) ≠ 0), show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at he
  unfold demand
  norm_num at he ⊢
  linarith only [he, Real.log_two_lt_d9, Real.log_three_gt_d9]

private theorem branch_left (ha : 0.94 ≤ a) (hD : D ∈ Icc (0.998:ℝ) 1)
    (hs : 0 ≤ s) : Branch 2.0472 a D s 0.865 0.62 0.865 0 0 (1/2) := by
  have hw : 2*0.865 < 2.0472*(1+a) := by linarith only [ha]
  have hD0 : 0 < D := by linarith only [hD.1]
  have hsg : (1/2)*((2.0472*(1+a)-2*0.865)*(D-0)) ≤ 2*0.865*(a+0) := by
    linarith only [ha, mul_le_mul_of_nonneg_left hD.2 (sub_nonneg.mpr hw.le)]
  have hd := half_log ha hD.1
  constructor
  · rw [crest_at_right ha hw hD0 (by norm_num) hsg, logBranch, mul_zero, add_zero,
      show Real.log (1/2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    linarith only [hd, hs]
  intro _
  have hz : demand 2.0472 a 0 ≤ 5 := by
    refine (demand_mono_a (by norm_num) (by norm_num) ha le_rfl).trans ?_
    unfold demand
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(1+0.94)/(0.94+0))]
  have hL : 7 ≤ 0.865/ρ :=
    (le_div_iff₀ rate_window.1).mpr (by linarith only [rate_window.2])
  have hN : 5 ≤ 0.62/ρ :=
    (le_div_iff₀ rate_window.1).mpr (by linarith only [rate_window.2])
  rw [mul_zero]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hz,hL,hN,hd,Real.log_two_lt_d9,hs]

theorem tail_left_window (ha : 0.94 ≤ a) (hD : D ∈ Icc (0.998:ℝ) 1) (hs : 0 ≤ s) :
    Window a 0.87 D s 0.865 0.62 0.865 0 0 0 0 0 (1/2) := by
  have ha0 : 0 < a := by linarith only [ha]
  refine ⟨ha0, by norm_num, by linarith only [hD.1], by norm_num, by norm_num,
    by norm_num, le_rfl, by norm_num, Or.inl ⟨rfl, by norm_num⟩, Or.inl le_rfl,
    ⟨le_rfl, by positivity⟩, by norm_num, ?_, ?_, Or.inl ⟨rfl,rfl⟩,
    branch_left ha hD hs, Or.inl rfl⟩ <;> simp

/-- Evaluate the good-row bound at the actual minimizer to recover
the exponential form of the refund, including the factor a. -/
private theorem right_paid (ha : 0.94 ≤ a) :
    1*0.166 ≤ a*(1-Real.exp (-(1*0.38/(2.0472*a)))) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hF : (1:ℝ) ≤ 2.0472 := by norm_num
  have hg : 0.166 ≤ refund 2.0472 a 0.38 :=
    le_trans (by norm_num [refund]) (refund_mono hF (by norm_num) ha (by norm_num))
  let y := Real.exp (-0.38/(2.0472*a))/2.0472
  obtain ⟨hy, _, he⟩ := cutPsi_lower_attained hF ha0 (by norm_num : (0:ℝ) ≤ 0.38)
  have hgood := good_row (s := 0) (h := (1-a)/2.0472) hF ha0 (by ring)
    (by norm_num : (1:ℝ) ∈ Icc 0 1) (by norm_num : (0:ℝ) ≤ 0.38) hy.le
  have hr : rowTerm 2.0472 ((1-a)/2.0472) 0 y 0 = a*cutPsi 2.0472 y := by
    simp only [rowTerm, mul_zero, zero_div, zero_sub, sub_zero, add_zero, cutPsi]
    ring
  rw [one_mul, one_mul, ← neg_div, he]
  rw [hr, one_mul, one_mul] at hgood
  exact hg.trans hgood

private theorem right_zero (hD : 0.998 ≤ D) :
    (1-1/2)*0.10+(1/2)*0+0.38*(1-1/2) ≤ 0.87*Real.log (1+D*(1/2)/0.87) := by
  have hratio : 1+0.5 ≤ 1+D*(1/2)/0.87 := by
    apply add_le_add_right
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hD]
  have hlog := Real.log_le_log (by norm_num) hratio
  have hlo := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((1+0.5:ℝ))⁻¹)
  rw [Real.log_inv] at hlo
  linarith only [hlog,hlo]

private theorem right_pool :
    (0.38:ℝ) ≤ (min 0.865 (0.62/(1-1/2)) +
      2*ρ*0.936*Real.log (1/2)/(1-1/2))/(1+2*ρ) := by
  rw [le_div_iff₀ (by linarith only [rate_window.1] : 0 < 1+2*ρ),
    show min (0.865:ℝ) (0.62/(1-1/2)) = 0.865 by norm_num,
    show Real.log (1/2) = -Real.log 2 by rw [one_div, Real.log_inv],
    show (1-1/2:ℝ) = 1/2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le rate_window.1.le,
    rate_window.2]

private theorem branch_right (ha : 0.94 ≤ a) (hD : D ∈ Icc (0.998:ℝ) 1)
    (hend : demand 2.0472 a D ≤ s) :
    Branch 2.0472 a D s 0.865 0.62 0.936 0.166 (1/2) 1 := by
  have hw : 2*0.936 < 2.0472*(1+a) := by linarith only [ha]
  have hg : 0.166 < D := by linarith only [hD.1]
  have hsg : 1*((2.0472*(1+a)-2*0.936)*(D-0.166)) ≤ 2*0.936*(a+0.166) := by
    linarith only [ha, mul_le_mul_of_nonneg_left hD.2 (sub_nonneg.mpr hw.le)]
  refine ⟨?_, by norm_num⟩
  rw [crest_at_right ha hw hg (by norm_num) hsg, logBranch, mul_one, sub_self, zero_mul,
    add_zero, Real.log_one, mul_zero, add_zero]
  exact hend

theorem tail_right_window (ha : 0.94 ≤ a) (hD : D ∈ Icc (0.998:ℝ) 1)
    (hend : demand 2.0472 a D ≤ s) :
    Window a 0.87 D s 0.865 0.62 0.936 0 0.10 0.38 0.166 (1/2) 1 := by
  refine ⟨by linarith only [ha], by norm_num, by linarith only [hD.1], by norm_num,
    by norm_num, by norm_num, by norm_num, le_rfl, Or.inr ⟨rfl, by norm_num⟩,
    Or.inr ⟨by norm_num, ?_⟩, ⟨by norm_num, by linarith only [ha]⟩, by norm_num,
    right_paid ha, right_zero hD.1, Or.inr ⟨by norm_num, by norm_num, right_pool⟩,
    branch_right ha hD hend, Or.inl rfl⟩
  rw [show Real.log (1/2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  linarith only [Real.log_two_lt_d9]

end JointEntropy.Hex
