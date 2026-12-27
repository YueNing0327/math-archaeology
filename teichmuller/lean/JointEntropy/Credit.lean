import JointEntropy.BudgetDefs

/-! Seven-next §3.1 (5): certify the directed credit on a whole window
from its left endpoint. The bound e ≤ Fa is used separately in the refund. -/

namespace JointEntropy

/-- Interpolate from l to 1, without dividing by 1-b at the all-bad endpoint. -/
private theorem credit_log_chord {l b : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Icc l 1) :
    ((1-b)/(1-l)) * Real.log l ≤ Real.log b := by
  have hd : 0 < 1-l := sub_pos.mpr hl.2
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hl.1) (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
    (div_nonneg (sub_nonneg.mpr hb.2) hd.le)
    (div_nonneg (sub_nonneg.mpr hb.1) hd.le)
    (by rw [← add_div, show 1-b+(b-l) = 1-l by ring, div_self hd.ne'])
  simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at h
  rw [show (1-b)/(1-l)*l + (b-l)/(1-l) = b by field_simp; ring] at h
  exact h

/-- The left-endpoint checks in (5) force the logarithmic price and pay
for both the overlap credit and the zero-height endpoint. -/
theorem credit_window {ρ L N a D l b e : ℝ}
    (hr : 0 < ρ) (hL : 0 < L) (hN : 0 < N) (ha : 0 < a) (hD : 0 ≤ D)
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Icc l 1) (he : 0 ≤ e)
    (hpool : e ≤ (min L (N/(1-l))+2*ρ*L*Real.log l/(1-l))/(1+2*ρ))
    (hzero : e ≤ a*Real.log (1+D*l/a)/(1-l)) :
    let P := min (L*(1-b)) N
    let J := min (-2*L*Real.log b) (P/ρ)
    J = -2*L*Real.log b ∧ e*(1-b) ≤ (P-ρ*J)/(1+2*ρ) ∧
      e*(1-b) ≤ a*Real.log (1+D*b/a) := by
  intro P J
  have hd : 0 < 1-l := sub_pos.mpr hl.2
  have hb1 : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have hbl : 1-b ≤ 1-l := sub_le_sub_left hb.1 1
  have hdρ : 0 < 1+2*ρ := by positivity
  have hmin : min L (N/(1-l)) * (1-b) ≤ P := by
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hb1) ?_
    calc
      _ ≤ N/(1-l) * (1-b) := mul_le_mul_of_nonneg_right (min_le_right _ _) hb1
      _ ≤ N/(1-l) * (1-l) := mul_le_mul_of_nonneg_left hbl (div_nonneg hN.le hd.le)
      _ = N := div_mul_cancel₀ N hd.ne'
  have hlog : 2*ρ*L*Real.log l/(1-l) * (1-b) ≤ 2*ρ*L*Real.log b := by
    rw [show 2*ρ*L*Real.log l/(1-l) * (1-b) =
      2*ρ*L * ((1-b)/(1-l) * Real.log l) by ring]
    exact mul_le_mul_of_nonneg_left (credit_log_chord hl hb) (by positivity)
  have hbudget : e*(1-b)*(1+2*ρ) ≤ P - ρ*(-2*L*Real.log b) := by
    linarith only [hmin, hlog, mul_le_mul_of_nonneg_right ((le_div_iff₀ hdρ).mp hpool) hb1]
  have hJ : J = -2*L*Real.log b := by
    apply min_eq_left
    apply (le_div_iff₀ hr).mpr
    linarith only [hbudget, mul_nonneg (mul_nonneg he hb1) hdρ.le]
  refine ⟨hJ, by rw [hJ]; exact (le_div_iff₀ hdρ).mpr hbudget, ?_⟩
  have hl0 : 0 ≤ D*l/a := div_nonneg (mul_nonneg hD hl.1.le) ha.le
  calc
    _ ≤ e*(1-l) := mul_le_mul_of_nonneg_left hbl he
    _ ≤ a*Real.log (1+D*l/a) := (le_div_iff₀ hd).mp hzero
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb.1 hD) ha.le) 1)) ha.le

/-- With credit switched off there is no need to force the logarithmic branch,
even when the left endpoint for window checks is zero. -/
theorem credit_zero {ρ L N a D b : ℝ} (hr : 0 < ρ) (hL : 0 < L) (hN : 0 < N)
    (ha : 0 < a) (hD : 0 ≤ D) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    let P := min (L*(1-b)) N
    let J := min (-2*L*Real.log b) (P/ρ)
    0 ≤ J ∧ 0*(1-b) ≤ (P-ρ*J)/(1+2*ρ) ∧ 0*(1-b) ≤ a*Real.log (1+D*b/a) := by
  intro P J
  have hP : 0 ≤ P := le_min (mul_nonneg hL.le (sub_nonneg.mpr hb.2)) hN.le
  have hJ : J*ρ ≤ P := (le_div_iff₀ hr).mp (min_le_right _ _)
  have hlog : Real.log b ≤ 0 := Real.log_nonpos hb.1.le hb.2
  rw [zero_mul]
  refine ⟨le_min (mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog)
    (div_nonneg hP hr.le), ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr (by rw [mul_comm]; exact hJ)) (by positivity)
  · exact mul_nonneg ha.le (Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hD hb.1.le) ha.le)))

end JointEntropy
