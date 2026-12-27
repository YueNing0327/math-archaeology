import JointEntropy.TenTariff
import JointEntropy.TenDualNumbers

/-! ten-normal.md §2: compare the dual costs on the entire slope
interval. Subtract the desired quadratic lower bound from a²T′(a);
the remaining function first increases, then decreases. -/
noncomputable section
open Set
namespace JointEntropy.Ten

variable {a q : ℝ}

/-- The two logarithms are evaluated at positive arguments. -/
theorem T_hasDerivAt (ha : a ∈ Ioc (0:ℝ) 0.431) :
    HasDerivAt T ((8*(a-Real.log (1+a)) +
      3.125/1.58^2*(Real.log (1-1.58*a)+1.58*a))/a^2) a := by
  have ha₀ := ha.1
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1-1.58*a := by linarith only [ha.2]
  have h := hasDerivAt_id' a
  have h1 := h.const_add 1
  have h2 := (h.const_mul 1.58).const_sub 1
  have hc : HasDerivAt C (8*Real.log (1+a)) a := by
    convert ((h1.mul (h1.log h₁.ne')).sub h).const_mul 8 using 1
    · rfl
    · field_simp
      ring
  have he : HasDerivAt E (-(3.125/1.58)*Real.log (1-1.58*a)) a := by
    convert ((h2.mul (h2.log h₂.ne')).add (h.const_mul 1.58)).const_mul
      (3.125/1.58^2) using 1
    · rfl
    · field_simp
      ring
  convert (hc.sub he).div h ha₀.ne' using 1
  · rfl
  · simp only [Pi.sub_apply, C, E]
    ring

private def gap (a : ℝ) :=
  8*(a-Real.log (1+a)) + 3.125/1.58^2*(Real.log (1-1.58*a)+1.58*a) - 0.017*a^2

private def curvature (a : ℝ) := 8/(1+a) - 3.125/(1-1.58*a) - 0.034

private theorem gap_deriv (ha : a ∈ Icc (0:ℝ) 0.431) :
    HasDerivAt gap (a * curvature a) a := by
  have h₁ : 0 < 1+a := by linarith only [ha.1]
  have h₂ : 0 < 1-1.58*a := by linarith only [ha.2]
  have h := hasDerivAt_id' a
  have hl := ((h.sub ((h.const_add 1).log h₁.ne')).const_mul 8)
  have hr := (((h.const_mul 1.58).const_sub 1).log h₂.ne').add (h.const_mul 1.58)
  convert (hl.add (hr.const_mul (3.125/1.58^2))).sub ((h.pow 2).const_mul 0.017) using 1
  · rfl
  · unfold curvature
    set b := 1-1.58*a with he
    have hb : 0 < b := h₂
    field_simp
    rw [he]
    ring

private theorem curvature_anti : AntitoneOn curvature (Icc (0:ℝ) 0.431) := by
  intro x hx y hy hxy
  unfold curvature
  have hx₁ : 0 < 1+x := by linarith only [hx.1]
  have hy₂ : 0 < 1-1.58*y := by linarith only [hy.2]
  exact sub_le_sub (sub_le_sub
    (div_le_div_of_nonneg_left (by norm_num) hx₁ (by linarith only [hxy]))
    (div_le_div_of_nonneg_left (by norm_num) hy₂ (by linarith only [hxy]))) le_rfl

private theorem gap_nonneg (ha : a ∈ Icc (0:ℝ) 0.431) : 0 ≤ gap a := by
  rcases le_total 0 (curvature a) with h | h
  · have hsub : Icc (0:ℝ) a ⊆ Icc 0 0.431 := Icc_subset_Icc_right ha.2
    have hm : MonotoneOn gap (Icc 0 a) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun x => x * curvature x) (convex_Icc _ _)
        (fun x hx => (gap_deriv (hsub hx)).continuousAt.continuousWithinAt)
      · exact fun x hx => (gap_deriv (hsub (interior_subset hx))).hasDerivWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact mul_nonneg hx'.1 (h.trans (curvature_anti (hsub hx') ha hx'.2))
    have h0 : gap 0 = 0 := by simp [gap]
    exact h0.ge.trans (hm (left_mem_Icc.mpr ha.1) (right_mem_Icc.mpr ha.1) ha.1)
  · have hsub : Icc a (0.431:ℝ) ⊆ Icc 0 0.431 := Icc_subset_Icc_left ha.1
    have hm : AntitoneOn gap (Icc a 0.431) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x => x * curvature x) (convex_Icc _ _)
        (fun x hx => (gap_deriv (hsub hx)).continuousAt.continuousWithinAt)
      · exact fun x hx => (gap_deriv (hsub (interior_subset hx))).hasDerivWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos (hsub hx').1
          ((curvature_anti ha (hsub hx') hx'.1).trans h)
    have h1 : 0 < gap 0.431 := sub_pos.mpr T_slope_right
    exact h1.le.trans (hm (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2)

theorem T_deriv_lower (ha : a ∈ Ioc (0:ℝ) 0.431) : (0.017 : ℝ) ≤ deriv T a := by
  rw [(T_hasDerivAt ha).deriv, le_div_iff₀ (sq_pos_of_pos ha.1)]
  exact sub_nonneg.mp (gap_nonneg (Ioc_subset_Icc_self ha))

theorem T_strictMono : StrictMonoOn T (Ioc (0:ℝ) 0.431) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (T_hasDerivAt hx).continuousAt.continuousWithinAt)
  exact fun _ hx => lt_of_lt_of_le (by norm_num) (T_deriv_lower (interior_subset hx))

theorem T_mono : MonotoneOn T (Ioc (0:ℝ) 0.431) := T_strictMono.monotoneOn

theorem T_bounds_strict (hq : admissible q) : T q ∈ Ioo (0.599:ℝ) 0.600 := by
  have hq' : q ∈ Ioc (0:ℝ) 0.431 := ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2⟩
  exact ⟨T_left.trans_le (T_mono (by norm_num) hq' hq.1),
    (T_mono hq' (by norm_num) hq.2).trans_lt T_right⟩

theorem T_bounds (hq : admissible q) : T q ∈ Icc (0.599:ℝ) 0.600 :=
  Ioo_subset_Icc_self (T_bounds_strict hq)

end JointEntropy.Ten
