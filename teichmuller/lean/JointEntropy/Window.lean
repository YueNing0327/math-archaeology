import JointEntropy.Criterion
import JointEntropy.Credit
import JointEntropy.Demand
import JointEntropy.Peak

/-!
Seven-next §3.1: soundness of the two alternatives in the margin check.
This is a real-arithmetic certificate interface for one closed interval of b.
It neither assumes nor constructs a list of boxes covering the (z,p) domain.
-/

namespace JointEntropy

variable {a₀ D₀ s₀ a D s L N b l r : ℝ}

/-- The same choice of e works after increasing a, D, and s. In particular
the terms containing both a and 1+a are transported together. -/
theorem BudgetTest.mono (h : BudgetTest a₀ D₀ s₀ L N b)
    (ha₀ : 0 < a₀) (hD₀ : 0 ≤ D₀) (ha : a₀ ≤ a) (hD : D₀ ≤ D) (hs : s₀ ≤ s)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : BudgetTest a D s L N b := by
  obtain ⟨e, he, hemax, hpool, hzero, hcost⟩ := h
  have hF : (1:ℝ) ≤ 1.776 := by norm_num
  have ha' := ha₀.trans_le ha
  have hx := mul_nonneg hD₀ hb.1
  have hxx := mul_le_mul_of_nonneg_right hD hb.1
  refine ⟨e, he, hemax.trans (mul_le_mul_of_nonneg_left ha (by norm_num)), hpool, ?_, ?_⟩
  · refine (hzero.trans (reserve_mono ha₀ ha hx)).trans ?_
    have hx' := div_nonneg hx ha'.le
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right hxx ha'.le) 1)) ha'.le
  · have hq := add_nonneg hx (mul_nonneg (sub_nonneg.mpr hb.2)
      (refund_nonneg hF ha₀ he hemax))
    have hqq := add_le_add hxx
      (mul_le_mul_of_nonneg_left (refund_mono hF ha₀ ha he) (sub_nonneg.mpr hb.2))
    exact (demand_mono_q hF ha' hq hqq).trans ((demand_mono_a hF ha₀ ha hq).trans
      (hcost.trans (add_le_add_left hs _)))

/-- With e = 0, check the two affine endpoints, the constant penalty at
the left endpoint, and the peak of the logarithmic branch. The endpoint
l = 0 is allowed: no logarithm is evaluated there. -/
def PlainMargin (a D s L N l r : ℝ) : Prop :=
  let A₀ := 12*Real.log 2
  demand 1.776 a (D*l) - A₀*L*(1-l) ≤ s ∧
  demand 1.776 a (D*r) - A₀*L*(1-r) ≤ s ∧
  demand 1.776 a (D*l) - A₀*N ≤ s ∧
  logBranch 1.776 a D 0 L (peak 1.776 a D 0 L l r) ≤ s

/-- With e > 0, give witnesses to (5) and a nonnegative lower bound g
for the refund. Only the peak for this rounded-down g needs checking. -/
def CreditMargin (a D s L N l r : ℝ) : Prop :=
  let ρ := rate (1/6)
  0 < l ∧ ∃ e g : ℝ, 0 < e ∧
    e ≤ (min L (N/(1-l))+2*ρ*L*Real.log l/(1-l))/(1+2*ρ) ∧
    e ≤ 1.776*a ∧
    e ≤ a*Real.log (1+D*l/a)/(1-l) ∧
    g ∈ Set.Icc 0 (refund 1.776 a e) ∧
    logBranch 1.776 a D g L (peak 1.776 a D g L l r) ≤ s

/-- Exact inequalities to be supplied for a cell by a separate interval
calculation. L and N are fixed across the entire cell and in both budgets. -/
structure WindowCheck (a D s L N l r : ℝ) : Prop where
  ha : 0 < a
  hD : 0 < D
  hs : 0 < s
  hL : 0 < L
  hN : 0 < N
  hw : 2*L < 1.776*(1+a)
  hl : 0 ≤ l
  hr : r ≤ 1
  margin : PlainMargin a D s L N l r ∨ CreditMargin a D s L N l r

private theorem window_rate : 0 < rate (1/6) :=
  (rate_strict_bounds ⟨le_rfl, by norm_num⟩).1

private theorem window_price (x : ℝ) : x / rate (1/6) = 12*Real.log 2*x := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold rate
  field_simp
  ring

/-- Soundness at the lower coefficients, including b = 1. -/
theorem WindowCheck.at_lower (h : WindowCheck a D s L N l r)
    (hb : b ∈ Set.Icc l r) (hb0 : 0 < b) : BudgetTest a D s L N b := by
  have hF : (1:ℝ) ≤ 1.776 := by norm_num
  have hb1 := hb.2.trans h.hr
  have hlog {g : ℝ} (hg : 0 ≤ g) (hpeak : logBranch 1.776 a D g L
      (peak 1.776 a D g L l r) ≤ s) :
      demand 1.776 a (D*b+(1-b)*g) ≤ s + -2*L*Real.log b := by
    have hmax := (logBranch_peak hF h.ha h.hD.le hg h.hL h.hw h.hl hb hb0 h.hr).trans hpeak
    unfold logBranch at hmax
    linarith only [hmax]
  unfold BudgetTest
  intro ρ P J
  rcases h.margin with plain | credit
  · obtain ⟨hl, hr, hc, hpeak⟩ := plain
    obtain ⟨_, hpool, hzero⟩ :=
      credit_zero window_rate h.hL h.hN h.ha h.hD.le ⟨hb0, hb1⟩
    refine ⟨0, le_rfl, mul_nonneg (by norm_num) h.ha.le, hpool, hzero, ?_⟩
    have hconst := demand_mono_q hF h.ha (mul_nonneg h.hD.le h.hl)
      (mul_le_mul_of_nonneg_left hb.1 h.hD.le)
    have haff := (affine_branch (K := 12*Real.log 2*L) hF h.ha h.hD.le h.hl hb).trans
      (max_le hl hr)
    have hlog' := hlog le_rfl hpeak
    simp only [refund, zero_div, zero_mul, mul_zero, add_zero] at hlog' ⊢
    apply sub_le_iff_le_add'.mp
    unfold J P ρ
    rw [← min_div_div_right window_rate.le, window_price, window_price]
    exact le_min (by linarith only [hlog'])
      (le_min (by linarith only [haff]) (by linarith only [hconst, hc]))
  · obtain ⟨hl, e, g, he, hpool, hemax, hzero, hg, hpeak⟩ := credit
    have hl1 : l < 1 := by
      refine lt_of_le_of_ne (hb.1.trans hb1) ?_
      intro heq
      rw [heq, sub_self, div_zero] at hzero
      exact he.not_ge hzero
    obtain ⟨hJ, hcap, hz⟩ := credit_window window_rate h.hL h.hN h.ha h.hD.le
      ⟨hl, hl1⟩ ⟨hb.1, hb1⟩ he.le hpool hzero
    refine ⟨e, he.le, hemax, hcap, hz, ?_⟩
    change J = -2*L*Real.log b at hJ
    rw [hJ]
    have hq := add_nonneg (mul_nonneg h.hD.le hb0.le) (mul_nonneg (sub_nonneg.mpr hb1) hg.1)
    exact (demand_mono_q hF h.ha hq
      (add_le_add_right (mul_le_mul_of_nonneg_left hg.2 (sub_nonneg.mpr hb1)) _)).trans
      (hlog hg.1 hpeak)

/-- The cell inequalities suffice at every positive width in the closed
window, for all actual coefficients above the three certified lower bounds. -/
theorem WindowCheck.sound (h : WindowCheck a₀ D₀ s₀ L N l r)
    (ha : a₀ ≤ a) (hD : D₀ ≤ D) (hs : s₀ ≤ s)
    (hb : b ∈ Set.Icc l r) (hb0 : 0 < b) : BudgetTest a D s L N b :=
  (h.at_lower hb hb0).mono h.ha h.hD.le ha hD hs ⟨hb0.le, hb.2.trans h.hr⟩

end JointEntropy
