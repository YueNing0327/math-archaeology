import JointEntropy.PentCreditRows

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

variable {h w q j u γ β B : ℝ}
theorem Choice.control (c : Choice u β B) (hu : u ∈ Icc (0:ℝ) 1) :
    (0 ≤ β ∧ β ≤ 1) ∧ B ≤ 0.883 ∧ B ≤ 1.12*u ∧ (β = 0 ∨ 0.36 ≤ u) ∧
      (u < 0.79 → B ≤ 0.86*u) := by
  obtain ⟨hl,hh⟩ := hu
  rcases c with ⟨rfl,rfl⟩|⟨hx,rfl,rfl⟩|⟨⟨hx,hy⟩,rfl,rfl⟩|⟨⟨hx,hy⟩,rfl,rfl⟩
  all_goals
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals norm_num [div_eq_mul_inv] at *
    all_goals first | linarith | right; linarith | intro; linarith

theorem linear_gain (hg : γ ∈ Icc (0.873:ℝ) 0.894) {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    1-m ≤ dualGain γ m := by
  have hp : 0 < γ := by linarith only [hg.1]
  have hu : γ ≤ 1 := by linarith only [hg.2]
  have ht : 0 < (1+m)/2 := by linarith only [hm.1]
  have hx := Real.rpow_le_rpow_of_exponent_ge ht (by linarith only [hm.2]) ((one_le_div hp).mpr hu)
  rw [Real.rpow_one] at hx
  have hn := Real.rpow_pos_of_pos ht (1/γ)
  have hy := Real.rpow_le_rpow_of_exponent_ge' (by linarith only [hx,hm.2] : (0:ℝ) ≤ 1-((1+m)/2)^(1/γ))
    (by linarith only [hn]) hp.le hu
  rw [Real.rpow_one] at hy
  unfold dualGain; linarith only [hy,hx]

theorem Q_zero {w : ℝ} (hw : 1 < w) : Q 0 w ≤ 1.061/(3*w) := by
  have hp : 0 < w := by linarith
  unfold Q; simp only [ite_eq_right hp.ne',ite_eq_right hw.not_ge,min_eq_left zero_le_one,
    min_eq_left hp.le,zero_pow (by decide : (5:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),
    mul_zero,zero_div,sub_zero]
  exact min_le_of_right_le (sub_le_self _ (by positivity))
theorem P_zero {w : ℝ} (hw : 1 < w) : P 0 w ≤ 0.514/w := by
  have hp : 0 < w := by linarith
  unfold P; simp only [ite_eq_right hp.ne',ite_eq_right hw.not_ge]
  exact min_le_of_right_le (sub_le_self _ (by positivity))

theorem Envelope.linear (e : Envelope h w q j u γ) {m : ℝ} (hf : 0 ≤ β*q)
    (hm : M (β*q) j ≤ m) (hu : m ≤ 1) (ha : q*B ≤ h/γ*(1-m)) : Paid γ h w q j β B := by
  have hx := div_pos e.hp (by linarith only [e.exponent.1] : 0 < γ)
  have ht := linear_gain e.exponent ⟨M_nn hf j,hm.trans hu⟩
  exact .inr ⟨hm.trans hu,ha.trans ((mul_le_mul_of_nonneg_left ((sub_le_sub_left hm 1).trans ht)
    hx.le).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) e.wp.le) e.jp.le)))⟩

theorem Envelope.large (e : Envelope h w q j u γ) (c : Choice u β B) (hw : 8 ≤ w) :
    Paid γ h w q j β B := by
  rcases le_or_gt (q*B) (0.032*w*j) with hA|hA
  · exact .inl hA
  obtain ⟨⟨hβ,hβ1⟩,hB,hBu,_⟩ := c.control e.angle
  have h1 : 1 < w := by linarith only [hw]
  obtain ⟨hz,hv⟩ := e.front 0 w le_rfl e.hp.le e.wp.le le_rfl
  have hw0 := e.wp
  have hq : q ≤ 0.045 := by
    have hle := (le_div_iff₀ (by positivity : (0:ℝ) < 3*w)).mp (hz.trans (Q_zero h1))
    nlinarith only [hle,hw]
  have hj : j ≤ 0.156 := by
    linarith only [mul_le_mul_of_nonneg_right hw e.jp.le,hA,mul_le_mul_of_nonneg_left hB e.qp.le,hq]
  have hf := mul_nonneg hβ e.qp.le
  refine e.linear (m := 0.34) hf ((M_mono hf e.jp.le ((mul_le_of_le_one_left e.qp.le hβ1).trans hq) hj).trans ?_) (by norm_num) ?_
  · rw [M,max_eq_right (by norm_num : (0.045:ℝ) ≤ 0.156),min_eq_left (by norm_num : (0.045:ℝ) ≤ 0.156),
      add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff]; norm_num
  · have hp : P 0 w ≤ 0.065 := (P_zero h1).trans ((div_le_iff₀ e.wp).mpr (by linarith only [hw]))
    have hx := div_pos e.hp (by linarith only [e.exponent.1] : 0 < γ)
    linarith only [mul_le_mul_of_nonneg_left hp hx.le,mul_le_mul_of_nonneg_left hBu e.qp.le,hv,hx]

theorem Envelope.tiny (e : Envelope h w q j u γ) (c : Choice u β B) (hh : h ≤ 0.0001) :
    Paid γ h w q j β B := by
  rcases le_or_gt (q*B) (0.032*w*j) with hA|hA
  · exact .inl hA
  obtain ⟨⟨hβ,hβ1⟩,_,_,hu,hB⟩ := c.control e.angle
  have hg : 0 < γ := by linarith only [e.exponent.1]
  have hx := div_pos e.hp hg
  have hx1 : h/γ ≤ 0.00012 := (div_le_iff₀ hg).mpr (by linarith only [e.exponent.1,hh])
  have hv := (e.front 0 0 le_rfl e.hp.le le_rfl e.wp.le).2
  rw [show P 0 0 = 1 by norm_num [P]] at hv
  have hb : q*B ≤ h/γ*0.86 := by
    linarith only [hv,mul_le_mul_of_nonneg_left (hB (e.small (by linarith only [hh]))) e.qp.le]
  have hf := mul_nonneg hβ e.qp.le
  have hf1 : β*q ≤ 0.00034 := by
    rcases hu with rfl|hu
    · norm_num
    · linarith only [mul_le_mul_of_nonneg_right hu e.qp.le,hv,hx1,mul_le_of_le_one_left e.qp.le hβ1]
  have hj : j ≤ 0.041 := by
    rcases le_total w 0.1 with hw|hw
    · have h1 : 1 < 1/w := (one_lt_div e.wp).mpr (by linarith only [hw])
      have he := e.jump 0 w le_rfl e.hp.le le_rfl
      rw [zero_div] at he
      have hp := he.trans (Q_zero h1)
      rw [← mul_div_assoc,div_div_eq_mul_div] at hp
      linarith only [hp,hw]
    · linarith only [hb,hx1,hA,mul_le_mul_of_nonneg_right hw e.jp.le]
  refine e.linear (m := 0.09) hf ((M_mono hf e.jp.le hf1 hj).trans ?_) (by norm_num) (by linarith only [hb,hx])
  rw [M,max_eq_right (by norm_num : (0.00034:ℝ) ≤ 0.041),min_eq_left (by norm_num : (0.00034:ℝ) ≤ 0.041),
    add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff]; norm_num
end JointEntropy.PentCredit
