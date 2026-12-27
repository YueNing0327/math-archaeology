import JointEntropy.QuartPlaneDefs
import JointEntropy.QuartAngle

/-! rank-chain §6.3–6.4. Cancel the charge at each packed column
before summing. The D₂ error multiplies L-v, not L. -/
open Set Teichmuller
namespace JointEntropy.Grid.Quart
variable {p v L : ℝ}

private theorem angle_one (hp : 1 < p) (hL : L ∈ Ioc (0:ℝ) 1)
    {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    kernel p q - q*(D₁ (L*q)-D₁ L) ≤ 0*(1-q) := by
  have hp' := zero_lt_one.trans hp
  have hr := sub_nonneg.mpr hq.2
  have hc := sub_nonneg.mpr ((div_le_one hp').mpr hp.le)
  have hK : kernel p q ≤ 1-q :=
    (mul_le_of_le_one_right (mul_nonneg hc hr) (sub_le_self _ (Real.rpow_nonneg hr p))).trans
      (mul_le_of_le_one_left hr (sub_le_self _ (by positivity)))
  have hl := hL.1
  have ht := hq.1
  have he : q*(D₁ (L*q)-D₁ L) = 2*(1-q)/L := by
    unfold D₁
    field_simp
    ring
  rw [zero_mul, sub_nonpos, he]
  refine hK.trans ((le_div_iff₀ hl).mpr ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hL.2.trans (by norm_num)) hr

/-- The cancellation statement covers empty decks and empty columns. -/
private theorem cancel_scaled {f : ℝ → ℝ} {c : ℝ}
    (hL : L ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc 0 L) (hc : 0 ≤ c)
    (h : L ∈ Ioc (0:ℝ) 1 → ∀ q ∈ Ioc (0:ℝ) 1,
      kernel p q - q*(f (L*q)-f L) ≤ c*(1-q)) :
    L*kernel p (v/L) + v*(f L+c) ≤ v*f v + c*L := by
  rcases hv.1.eq_or_lt with he|hv'
  · simp [← he, kernel, mul_nonneg hc hL.1]
  have hL' := hv'.trans_le hv.2
  have hq : v/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hv' hL', (div_le_one hL').mpr hv.2⟩
  have hu := mul_le_mul_of_nonneg_left (h ⟨hL',hL.2⟩ _ hq) hL.1
  rw [mul_sub, ← mul_assoc L (v/L), mul_div_cancel₀ _ hL'.ne',
    mul_left_comm L c, mul_sub L, mul_one, mul_div_cancel₀ _ hL'.ne'] at hu
  linarith only [hu]

theorem cancel_one (hp : 1 < p) (hL : L ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc 0 L) :
    L*kernel p (v/L)+v*(D₁ L+0) ≤ v*D₁ v+0*L :=
  cancel_scaled hL hv le_rfl fun hl _ hq => angle_one hp hl hq

theorem cancel_two (hp : 1 < p) (hr : RectTest 4 p)
    (hL : L ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc 0 L) :
    L*kernel p (v/L)+v*(D₂ L+tol L) ≤ v*D₂ v+tol L*L := by
  have hpp : p ∈ Ioc (1:ℝ) Cross.P :=
    ⟨hp, ((rect_iff (by norm_num) hp.le).mp hr).trans four_upper.le⟩
  have ht : 0 ≤ tol L := by unfold tol; split <;> norm_num
  exact cancel_scaled hL hv ht fun hl _ hq => angle hpp hl hq

end JointEntropy.Grid.Quart
