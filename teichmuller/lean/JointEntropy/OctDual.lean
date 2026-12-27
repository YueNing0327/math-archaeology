import JointEntropy.OctTariff
import JointEntropy.OctDualNumbers

/-! eight-normal.md §2: compare the dual costs on the entire slope
interval. Subtract the desired quadratic lower bound from a²T′(a);
the remaining function first increases, then decreases. -/
noncomputable section
open Set Filter
open scoped Topology
namespace JointEntropy.Oct

variable {a q : ℝ}

/-- At zero the numerator has zero first derivative. -/
private theorem cost_diff (ha : a ∈ Icc (0:ℝ) 0.613) :
    HasDerivAt (C - E) (6*Real.log (1+a) - (-(4.12/0.10)*Real.log (1-0.10*a))) a := by
  have ha₀ := ha.1
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1-0.10*a := by linarith only [ha.2]
  have h := hasDerivAt_id' a
  have h1 := h.const_add 1
  have h2 := (h.const_mul 0.10).const_sub 1
  have hc : HasDerivAt C (6*Real.log (1+a)) a := by
    convert ((h1.mul (h1.log h₁.ne')).sub h).const_mul 6 using 1
    · rfl
    · field_simp
      ring
  have he : HasDerivAt E (-(4.12/0.10)*Real.log (1-0.10*a)) a := by
    convert ((h2.mul (h2.log h₂.ne')).add (h.const_mul 0.10)).const_mul
      (4.12/0.10^2) using 1
    · rfl
    · field_simp
      ring
  exact hc.sub he

/-- The two logarithms are evaluated at positive arguments. -/
theorem T_hasDerivAt (ha : a ∈ Ioc (0:ℝ) 0.613) :
    HasDerivAt T ((6*(a-Real.log (1+a)) +
      4.12/0.10^2*(Real.log (1-0.10*a)+0.10*a))/a^2) a := by
  convert (cost_diff (Ioc_subset_Icc_self ha)).div (hasDerivAt_id' a) ha.1.ne' using 1
  · rfl
  · simp only [Pi.sub_apply, C, E]
    ring

private def gap (a : ℝ) :=
  6*(a-Real.log (1+a)) + 4.12/0.10^2*(Real.log (1-0.10*a)+0.10*a) - 0.005*a^2

private def curvature (a : ℝ) := 6/(1+a) - 4.12/(1-0.10*a) - 0.010

private theorem gap_deriv (ha : a ∈ Icc (0:ℝ) 0.613) :
    HasDerivAt gap (a * curvature a) a := by
  have h₁ : 0 < 1+a := by linarith only [ha.1]
  have h₂ : 0 < 1-0.10*a := by linarith only [ha.2]
  have h := hasDerivAt_id' a
  have hl := ((h.sub ((h.const_add 1).log h₁.ne')).const_mul 6)
  have hr := (((h.const_mul 0.10).const_sub 1).log h₂.ne').add (h.const_mul 0.10)
  convert (hl.add (hr.const_mul (4.12/0.10^2))).sub ((h.pow 2).const_mul 0.005) using 1
  · rfl
  · unfold curvature
    set b := 1-0.10*a with he
    have hb : 0 < b := h₂
    field_simp
    rw [he]
    ring

private theorem curvature_anti : AntitoneOn curvature (Icc (0:ℝ) 0.613) := by
  intro x hx y hy hxy
  unfold curvature
  have hx₁ : 0 < 1+x := by linarith only [hx.1]
  have hy₂ : 0 < 1-0.10*y := by linarith only [hy.2]
  exact sub_le_sub (sub_le_sub
    (div_le_div_of_nonneg_left (by norm_num) hx₁ (by linarith only [hxy]))
    (div_le_div_of_nonneg_left (by norm_num) hy₂ (by linarith only [hxy]))) le_rfl

private theorem gap_nonneg (ha : a ∈ Icc (0:ℝ) 0.613) : 0 ≤ gap a := by
  rcases le_total 0 (curvature a) with h | h
  · have hsub : Icc (0:ℝ) a ⊆ Icc 0 0.613 := Icc_subset_Icc_right ha.2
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
  · have hsub : Icc a (0.613:ℝ) ⊆ Icc 0 0.613 := Icc_subset_Icc_left ha.1
    have hm : AntitoneOn gap (Icc a 0.613) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x => x * curvature x) (convex_Icc _ _)
        (fun x hx => (gap_deriv (hsub hx)).continuousAt.continuousWithinAt)
      · exact fun x hx => (gap_deriv (hsub (interior_subset hx))).hasDerivWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos (hsub hx').1
          ((curvature_anti ha (hsub hx') hx'.1).trans h)
    have h1 : 0 < gap 0.613 := sub_pos.mpr T_slope_right
    exact h1.le.trans (hm (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2)

theorem T_deriv_lower (ha : a ∈ Ioc (0:ℝ) 0.613) : (0.005 : ℝ) ≤ deriv T a := by
  rw [(T_hasDerivAt ha).deriv, le_div_iff₀ (sq_pos_of_pos ha.1)]
  exact sub_nonneg.mp (gap_nonneg (Ioc_subset_Icc_self ha))

theorem T_strictMono : StrictMonoOn T (Ioc (0:ℝ) 0.613) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (T_hasDerivAt hx).continuousAt.continuousWithinAt)
  exact fun _ hx => lt_of_lt_of_le (by norm_num) (T_deriv_lower (interior_subset hx))

theorem T_mono : MonotoneOn T (Ioc (0:ℝ) 0.613) := T_strictMono.monotoneOn

theorem T_deriv_contact : (0.006:ℝ) < deriv T 0.612 := by
  rw [(T_hasDerivAt (a := 0.612) (by norm_num)).deriv, lt_div_iff₀ (by norm_num)]
  exact T_slope_contact

theorem T_deriv_cap : (0.005:ℝ) < deriv T 0.613 := by
  rw [(T_hasDerivAt (a := 0.613) (by norm_num)).deriv, lt_div_iff₀ (by norm_num)]
  exact T_slope_right

theorem T_strictMono_closed : StrictMonoOn T (Icc (0:ℝ) 0.613) := by
  have h0 : HasDerivAt (C-E) 0 0 := by
    simpa using cost_diff (a := 0) (by norm_num)
  have ht : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    have hn : (C-E) 0 = 0 := by simp [C, E]
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp h0).2
    have heq : T = slope (C-E) 0 := by
      funext x
      rw [slope_def_field, hn, sub_zero, sub_zero]
      rfl
    rwa [heq]
  intro x hx y hy hxy
  have hy' : y ∈ Ioc (0:ℝ) 0.613 := ⟨hx.1.trans_lt hxy, hy.2⟩
  rcases hx.1.eq_or_lt with rfl | h
  · have hm : y/2 ∈ Ioc (0:ℝ) 0.613 := ⟨half_pos hy'.1, (half_lt_self hy'.1).le.trans hy.2⟩
    refine lt_of_le_of_lt ?_ (T_strictMono hm hy' (half_lt_self hy'.1))
    rw [show T 0 = 0 by simp [T]]
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hm.1)]
      with a ha ha'
    exact T_mono ⟨ha, (mem_Iio.mp ha').le.trans hm.2⟩ hm (mem_Iio.mp ha').le
  · exact T_strictMono ⟨h, hx.2⟩ hy' hxy

theorem T_bounds_strict (hq : admissible q) : T q ∈ Ioo (0.258:ℝ) 0.259 := by
  have hq' : q ∈ Ioc (0:ℝ) 0.613 := ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2.trans (by norm_num)⟩
  exact ⟨T_left.trans_le (T_mono (by norm_num) hq' hq.1),
    (T_mono hq' (by norm_num) hq'.2).trans_lt T_right⟩

theorem T_bounds (hq : admissible q) : T q ∈ Icc (0.258:ℝ) 0.259 :=
  Ioo_subset_Icc_self (T_bounds_strict hq)

end JointEntropy.Oct
