import JointEntropy.BudgetDefs

/-!
# The capped entropy potential in seven-next §3

For x ≥ 0 the corrected potential is the minimum of psi on [x,Fx].
The interval has a convex graph, so the minimum is convex in x. Evaluating
the exponential supporting line at its minimizer gives both tilted minima.
-/

noncomputable section
namespace JointEntropy

open Set

variable {F a k x : ℝ}

@[simp] theorem psi_one : psi 1 = 0 := by simp [psi]

@[simp] theorem cutPsi_zero (F : ℝ) : cutPsi F 0 = 1 := by simp [cutPsi, psi]

theorem cutPsi_right (_hF : 1 ≤ F) (hx : 1 ≤ x) : cutPsi F x = psi x := by
  simp [cutPsi, positivePrice, neg_nonpos.mpr (Real.log_nonneg hx)]

theorem cutPsi_middle (hF : 1 ≤ F) (hxl : 1/F ≤ x) (hxr : x ≤ 1) :
    cutPsi F x = 0 := by
  rcases hxr.eq_or_lt with rfl | h
  · rw [cutPsi_right hF le_rfl, psi_one]
  have hF0 := zero_lt_one.trans_le hF
  have hx := (one_div_pos.mpr hF0).trans_le hxl
  have hlog := Real.log_le_log (one_div_pos.mpr hF0) hxl
  rw [one_div, Real.log_inv] at hlog
  rw [cutPsi, positivePrice, ite_eq_right (not_le.mpr (neg_pos.mpr (Real.log_neg hx h))),
    ite_eq_left (by linarith only [hlog] : -Real.log x ≤ Real.log F), Real.exp_neg,
    Real.exp_log hx, psi]
  field_simp
  ring

theorem cutPsi_left (hF : 1 ≤ F) (hx : 0 ≤ x) (hxl : x ≤ 1/F) :
    cutPsi F x = psi (F*x) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [psi]
  have hF0 := zero_lt_one.trans_le hF
  have h1 : 1/F ≤ 1 := (div_le_iff₀ hF0).mpr (by simpa using hF)
  rcases hxl.eq_or_lt with rfl | h
  · rw [cutPsi_middle hF le_rfl h1, mul_one_div_cancel hF0.ne', psi_one]
  have hlog := Real.log_lt_log hx' h
  rw [one_div, Real.log_inv] at hlog
  rw [cutPsi, positivePrice, ite_eq_right (not_le.mpr (neg_pos.mpr (Real.log_neg hx' (h.trans_le h1)))),
    ite_eq_right (by linarith only [hlog] : ¬ -Real.log x ≤ Real.log F), psi, psi,
    Real.log_mul hF0.ne' hx'.ne']
  ring

/-- Supporting line of psi with arbitrary slope t; no logarithm of zero is needed. -/
private theorem psi_tangent (hx : 0 ≤ x) (t : ℝ) :
    1 - Real.exp t + t*x ≤ psi x := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [psi, (Real.exp_pos t).le]
  have h := Real.add_one_le_exp (t - Real.log x)
  rw [Real.exp_sub, Real.exp_log hx', le_div_iff₀ hx'] at h
  unfold psi
  linarith only [h]

private theorem psi_nonnegative (hx : 0 ≤ x) : 0 ≤ psi x := by
  simpa using psi_tangent hx 0

private theorem psi_convex_aux : ConvexOn ℝ (Ici 0) psi := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have h := Real.convexOn_mul_log.2 hx hy hu hv huv
  simp only [smul_eq_mul, psi] at h ⊢
  linarith only [huv, h]

/-- The minimizer in the interval [x,Fx] is the point closest to 1. -/
private def project (F x : ℝ) := max x (min 1 (F*x))

private theorem project_mem (hF : 1 ≤ F) (hx : 0 ≤ x) :
    project F x ∈ Icc x (F*x) :=
  ⟨le_max_left _ _, max_le (le_mul_of_one_le_left hx hF) (min_le_right _ _)⟩

private theorem cutPsi_project (hF : 1 ≤ F) (hx : 0 ≤ x) :
    cutPsi F x = psi (project F x) := by
  have hF0 := zero_lt_one.trans_le hF
  rcases le_total x (1/F) with h | h
  · have hfx : F*x ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ hF0).mp h
    rw [cutPsi_left hF hx h, project, min_eq_right hfx,
      max_eq_right (le_mul_of_one_le_left hx hF)]
  have hfx : 1 ≤ F*x := by simpa [mul_comm] using (div_le_iff₀ hF0).mp h
  rw [project, min_eq_left hfx]
  rcases le_total x 1 with h' | h'
  · rw [max_eq_right h', cutPsi_middle hF h h', psi_one]
  · rw [max_eq_left h', cutPsi_right hF h']

theorem cutPsi_nonneg (hF : 1 ≤ F) (hx : 0 ≤ x) : 0 ≤ cutPsi F x := by
  rw [cutPsi_project hF hx]
  exact psi_nonnegative (hx.trans (project_mem hF hx).1)

private theorem cutPsi_le_psi_aux {z : ℝ} (hF : 1 ≤ F) (hx : 0 ≤ x)
    (hz : z ∈ Icc x (F*x)) : cutPsi F x ≤ psi z := by
  have hF0 := zero_lt_one.trans_le hF
  have hz0 := hx.trans hz.1
  have h1 : (1 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr zero_le_one
  rcases lt_or_ge x (1/F) with h | h
  · have hfx : F*x < 1 := by simpa [mul_comm] using (lt_div_iff₀ hF0).mp h
    rw [cutPsi_left hF hx h.le]
    exact psi_convex_aux.le_left_of_right_le'' (mem_Ici.mpr hz0) h1 hz.2 hfx
      (by rw [psi_one]; exact psi_nonnegative (hz0.trans hz.2))
  rcases le_or_gt x 1 with h' | h'
  · rw [cutPsi_middle hF h h']
    exact psi_nonnegative hz0
  · rw [cutPsi_right hF h'.le]
    exact psi_convex_aux.le_right_of_left_le'' h1 (mem_Ici.mpr hz0) h' hz.1
      (by rw [psi_one]; exact psi_nonnegative hx)

theorem cutPsi_convex (hF : 1 ≤ F) : ConvexOn ℝ (Ici 0) (cutPsi F) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [mem_Ici, smul_eq_mul] at hx hy ⊢
  have px := project_mem hF hx
  have py := project_mem hF hy
  have h := psi_convex_aux.2 (mem_Ici.mpr (hx.trans px.1)) (mem_Ici.mpr (hy.trans py.1)) hu hv huv
  simp only [smul_eq_mul] at h
  rw [cutPsi_project hF hx, cutPsi_project hF hy]
  refine (cutPsi_le_psi_aux hF (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)) ?_).trans h
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left px.1 hu) (mul_le_mul_of_nonneg_left py.1 hv),
    by linarith only [mul_le_mul_of_nonneg_left px.2 hu, mul_le_mul_of_nonneg_left py.2 hv]⟩

/-- The increasing linear tilt reaches its minimum on the left branch. -/
theorem cutPsi_lower (hF : 1 ≤ F) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    a*(1-Real.exp (-k/(F*a))) ≤ a*cutPsi F x + k*x := by
  have hf := zero_lt_one.trans_le hF
  have hm := project_mem hF hx
  have ht := psi_tangent (hx.trans hm.1) (-k/(F*a))
  have hs := mul_le_mul_of_nonpos_left hm.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (mul_pos hf ha).le)
  have he : a * ((-k/(F*a)) * (F*x)) = -(k*x) := by field_simp
  rw [cutPsi_project hF hx]
  linarith only [mul_le_mul_of_nonneg_left ht ha.le, mul_le_mul_of_nonneg_left hs ha.le, he]

/-- The decreasing linear tilt reaches its minimum on the right branch. -/
theorem cutPsi_upper (hF : 1 ≤ F) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    a*(1-Real.exp (k/a)) ≤ a*cutPsi F x - k*x := by
  have hm := project_mem hF hx
  have ht := psi_tangent (hx.trans hm.1) (k/a)
  have hs := mul_le_mul_of_nonneg_left hm.1 (div_nonneg hk ha.le)
  have he : a * (k/a * x) = k*x := by field_simp
  rw [cutPsi_project hF hx]
  linarith only [mul_le_mul_of_nonneg_left ht ha.le, mul_le_mul_of_nonneg_left hs ha.le, he]

theorem cutPsi_lower_attained (hF : 1 ≤ F) (ha : 0 < a) (hk : 0 ≤ k) :
    let y := Real.exp (-k/(F*a)) / F
    0 < y ∧ y ≤ 1/F ∧ a*(1-Real.exp (-k/(F*a))) = a*cutPsi F y + k*y := by
  have hf := zero_lt_one.trans_le hF
  have hy := div_pos (Real.exp_pos (-k/(F*a))) hf
  have hle := div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (mul_pos hf ha).le)) hf.le
  refine ⟨hy, hle, ?_⟩
  rw [cutPsi_left hF hy.le hle, mul_div_cancel₀ _ hf.ne', psi, Real.log_exp]
  field_simp
  ring

theorem cutPsi_upper_attained (hF : 1 ≤ F) (ha : 0 < a) (hk : 0 ≤ k) :
    let y := Real.exp (k/a)
    1 ≤ y ∧ a*(1-Real.exp (k/a)) = a*cutPsi F y - k*y := by
  have hy := Real.one_le_exp (div_nonneg hk ha.le)
  refine ⟨hy, ?_⟩
  rw [cutPsi_right hF hy, psi, Real.log_exp]
  field_simp
  ring

end JointEntropy
