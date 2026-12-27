import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scalar allocation of column entropy

The endpoint value of the quotient is explicit. The proof of the main inequality
works with H throughout, so no division (or series convergence) is needed there.
-/

noncomputable section
namespace JointEntropy

open Set Filter

def H (x : ℝ) : ℝ := Real.negMulLog x

def G (x : ℝ) : ℝ := if x = 1 then 1 else H x / (1 - x)

@[simp] theorem H_zero : H 0 = 0 := Real.negMulLog_zero
@[simp] theorem H_one : H 1 = 0 := Real.negMulLog_one
@[simp] theorem G_zero : G 0 = 0 := by simp [G]
@[simp] theorem G_one : G 1 = 1 := by simp [G]

theorem H_mul (x y : ℝ) : H (x * y) = y * H x + x * H y := Real.negMulLog_mul x y

theorem H_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ H x :=
  Real.negMulLog_nonneg hx.1 hx.2

theorem H_le {x : ℝ} (hx : 0 ≤ x) : H x ≤ 1 - x := Real.negMulLog_le_one_sub_self hx

theorem H_concave : ConcaveOn ℝ (Ici (0 : ℝ)) H := Real.concaveOn_negMulLog

@[fun_prop] theorem continuous_H : Continuous H := Real.continuous_negMulLog

/-- The derivative of the surplus has the sign of a log-concavity gap. -/
private theorem log_gap {b x : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    b * Real.log x ≤ Real.log (1 - b + b * x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) (show x ∈ Ioi 0 from hx)
    (sub_nonneg.mpr hb.2) hb.1 (sub_add_cancel 1 b)
  simpa only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] using h

/-- Division-free form, including all four sides of the closed unit square. -/
theorem H_core {b u : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    b * (1 - b) * (1 - u) + b ^ 2 * H u ≤ H (1 - b + b * u) := by
  let f := fun x : ℝ ↦ H (1 - b + b * x) - (b * (1 - b) * (1 - x) + b ^ 2 * H x)
  let f' := fun x : ℝ ↦ b * (b * Real.log x - Real.log (1 - b + b * x))
  have hanti : AntitoneOn f (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc 0 1)
      (by unfold f; fun_prop) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hpos : 0 < 1 - b + b * x := by
        rcases hb.1.eq_or_lt with h | h
        · simp [← h]
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hb.2) (mul_pos h hx0)
      have ha := ((hasDerivAt_id' x).const_mul b).const_add (1 - b)
      have hd := (Real.hasDerivAt_negMulLog hpos.ne').comp x ha
      have he := ((hasDerivAt_id' x).const_sub 1).const_mul (b * (1 - b))
      have hf := (Real.hasDerivAt_negMulLog hx0.ne').const_mul (b ^ 2)
      apply HasDerivAt.hasDerivWithinAt
      convert hd.sub (he.add hf) using 1
      · rfl
      unfold f'
      ring
    · intro x hx
      rw [interior_Icc] at hx
      exact mul_nonpos_of_nonneg_of_nonpos hb.1 (sub_nonpos.mpr (log_gap hb hx.1))
  have hend : f 1 = 0 := by simp [f]
  have h := hanti hu (right_mem_Icc.mpr zero_le_one) hu.2
  rw [hend] at h
  exact sub_nonneg.mp h

/-- Valid even at 1, where the expression for G as a quotient is not valid. -/
theorem H_eq_mul_G (x : ℝ) : H x = (1 - x) * G x := by
  by_cases h : x = 1
  · simp [h]
  · rw [G, ite_eq_right h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

/-- The form used for full proportions in eight §1 and seven-next §2. -/
theorem G_core {b u : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    1 - b + b * G u ≤ G (1 - b + b * u) := by
  rcases hb.1.eq_or_lt with h | hb0
  · simp [← h]
  rcases hu.2.eq_or_lt with h | hu1
  · simp [h]
  have h := H_core hb hu
  rw [H_eq_mul_G u, H_eq_mul_G (1 - b + b * u)] at h
  apply le_of_mul_le_mul_left _ (mul_pos hb0 (sub_pos.mpr hu1))
  linarith only [h]

theorem le_G {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ≤ G x := by
  have hc : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  simpa using G_core hc (left_mem_Icc.mpr zero_le_one)

theorem G_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : G x ≤ 1 := by
  rcases hx.2.eq_or_lt with h | h
  · simp [h]
  rw [G, ite_eq_right h.ne, div_le_iff₀ (sub_pos.mpr h), one_mul]
  exact H_le hx.1

/-- The separately specified endpoint is the actual continuous extension. -/
theorem continuousOn_G : ContinuousOn G (Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases hx1 : x = 1
  · subst x
    rw [ContinuousWithinAt, G_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := id) (h := fun _ ↦ 1)
      continuousWithinAt_id tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using le_G hy
    · filter_upwards [self_mem_nhdsWithin] with y hy using G_le_one hy
  · have hd : ContinuousWithinAt (fun y ↦ H y / (1 - y)) (Icc (0 : ℝ) 1) x :=
      continuous_H.continuousWithinAt.div (continuousWithinAt_const.sub continuousWithinAt_id)
        (sub_ne_zero.mpr (Ne.symm hx1))
    refine hd.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [eventually_ne_nhdsWithin hx1] with y hy
    simp [G, hy]

open scoped Topology in
/-- Sharpness at the good-rows endpoint (joint §1). This is necessary only
for the column inequality, and does not assert sharpness after integration. -/
theorem g_one_necessary {b a k : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * a * b + k * b * H u ≤ H (1 - b + b * u)) :
    k ≤ 1 - a := by
  have hg : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hc := (continuousOn_G 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT zero_lt_one)
    rwa [ContinuousWithinAt, G_one] at hc
  have hl : Tendsto (fun u ↦ a + k * G u) (𝓝[<] (1 : ℝ)) (𝓝 (a + k)) := by
    simpa using (hg.const_mul k).const_add a
  suffices a + k ≤ 1 by linarith
  apply le_of_tendsto hl
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
  have hb' : 0 ≤ 1 - b + b * u :=
    add_nonneg (sub_nonneg.mpr hb.2) (mul_nonneg hb.1.le hu.1)
  have h₁ := (h u ⟨hu.1, hu.2.le⟩).trans (H_le hb')
  rw [H_eq_mul_G u] at h₁
  apply le_of_mul_le_mul_left _ (mul_pos hb.1 (sub_pos.mpr hu.2))
  linarith only [h₁]

end JointEntropy
end
