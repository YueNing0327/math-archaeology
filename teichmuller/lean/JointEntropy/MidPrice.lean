import JointEntropy.PositivePrice
import JointEntropy.NegativePrice
import JointEntropy.Cycles

/-! unified_mid.md §1: common price for r = n - 2 ≥ 9.
All statements concern the actual minimum, not a smooth interpolation. -/

noncomputable section
namespace JointEntropy
open Set

def midB (r t : ℝ) : ℝ :=
  min (negativePrice 0.377 0.21 (1/0.153) t) (r * positivePrice 1.377 (t/r))

variable {r t u v : ℝ}

private theorem mid_r_pos (hr : 9 ≤ r) : 0 < r := by linarith

theorem midB_nonneg (hr : 9 ≤ r) (t : ℝ) : 0 ≤ midB r t :=
  le_min (negativePrice_nonneg (by norm_num) (by norm_num) _ _)
    (mul_nonneg (mid_r_pos hr).le (positivePrice_nonneg (by norm_num) _))

theorem midB_zero (hr : 9 ≤ r) (ht : t ≤ 0.21) : midB r t = 0 :=
  le_antisymm ((min_le_left _ _).trans_eq
    (negativePrice_eq_zero (by norm_num) (by norm_num) ht)) (midB_nonneg hr t)

theorem midB_continuous (_hr : 9 ≤ r) : Continuous (midB r) :=
  (negativePrice_continuous (by norm_num) (by norm_num) _).min
    (continuous_const.mul ((positivePrice_continuous (by norm_num)).comp
      (continuous_id'.div_const r)))

theorem midB_mono (hr : 9 ≤ r) : Monotone (midB r) := by
  have hr' := mid_r_pos hr
  intro x y h
  exact min_le_min (negativePrice_mono (by norm_num) (by norm_num) _ h)
    (mul_le_mul_of_nonneg_left
      (positivePrice_mono (by norm_num) (div_le_div_of_nonneg_right h hr'.le)) hr'.le)

private theorem scaled_slope_le (hr : 9 ≤ r) (huv : u ≤ v) :
    r*positivePrice 1.377 (v/r) - r*positivePrice 1.377 (u/r) ≤ 0.377*(v-u) := by
  have hr' := mid_r_pos hr
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (positivePrice_slope_le (by norm_num)
    (div_le_div_of_nonneg_right huv hr'.le)) hr'.le).trans_eq ?_
  rw [← sub_div, mul_left_comm, mul_div_cancel₀ _ hr'.ne']
  ring

theorem midB_slope_le (hr : 9 ≤ r) (huv : u ≤ v) : midB r v - midB r u ≤ 0.377*(v-u) := by
  have h₁ := negativePrice_slope_le (by norm_num : (0:ℝ) ≤ 0.377)
    (by norm_num : (0:ℝ) < 1/0.153) 0.21 huv
  have h₂ := scaled_slope_le hr huv
  rw [midB, midB]
  rcases le_total (negativePrice 0.377 0.21 (1/0.153) u) (r*positivePrice 1.377 (u/r))
    with h | h
  · rw [min_eq_left h]
    exact (sub_le_sub (min_le_left _ _) le_rfl).trans h₁
  · rw [min_eq_right h]
    exact (sub_le_sub (min_le_right _ _) le_rfl).trans h₂

theorem midB_exp_bound (_hr : 9 ≤ r) (t : ℝ) :
    midB r t ≤ 0.377*(t-1+Real.exp (-t)) :=
  (min_le_left _ _).trans (negativePrice_exp_bound ⟨by norm_num, le_rfl⟩
    (by norm_num) (by norm_num) (by norm_num) t)

theorem midB_cycle (_hr : 9 ≤ r) (t : ℝ) : midB r t ≤ r * positivePrice 1.377 (t/r) :=
  min_le_right _ _

theorem mid_balanced_price {V : Type*} [DecidableEq V] [Fintype V] (hr : 9 ≤ r)
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Ioc (0:ℝ) 1)
    (hn : (Fintype.card V : ℝ) ≤ r + 2)
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 1.377 (midB r) i j :=
  balanced_price_nonneg k L hk hL (by norm_num) (by norm_num) (mid_r_pos hr) hn
    (fun t ht => midB_zero hr (ht.trans (by norm_num))) (fun t _ => midB_cycle hr t)
      w hw hbal

/-- The perspective at r is no larger than that at 9. -/
private theorem scaled_nine (hr : 9 ≤ r) (s : ℝ) :
    r * positivePrice 1.377 (s/r) ≤ 9 * positivePrice 1.377 (s/9) := by
  have hr' := mid_r_pos hr
  obtain ⟨a, ha, he⟩ := positivePrice_attained (by norm_num : (1:ℝ) ≤ 1.377) (s/r)
  have hc : 0 ≤ (1+a)*Real.log (1+a)-a := by
    have h := positivePrice_affine_le ha 0
    rw [positivePrice_zero] at h
    linarith
  rw [he, mul_sub, mul_left_comm r a, mul_div_cancel₀ _ hr'.ne']
  linarith only [positivePrice_affine_le ha (s/9), mul_le_mul_of_nonneg_right hr hc]

private theorem mid_sentinel :
    9*positivePrice 1.377 (2.3/9) ≤ 0.377*(2.3-0.21) - (1/0.153)*0.377^2/2 := by
  have he := Real.exp_bound' (show (0:ℝ) ≤ 2.3/9 by norm_num) (by norm_num)
    (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  linarith only [he, positivePrice_le_exp (by norm_num : (1:ℝ) ≤ 1.377) (2.3/9)]

/-- Compare with the line of slope M; D need not already be on that line at 2.3. -/
theorem midB_tail (hr : 9 ≤ r) (ht : 2.3 ≤ t) :
    midB r t = r*positivePrice 1.377 (t/r) := by
  apply min_eq_right
  have hd := negativePrice_affine_le (by norm_num : (0:ℝ) < 1/0.153)
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 0.377)) 0.21 t
  linarith only [hd, scaled_slope_le hr ht, scaled_nine hr 2.3, mid_sentinel]

private theorem min_move_le {a x y : ℝ} (hxy : x ≤ y) :
    min a y - min a x ≤ y-x := by
  have h := abs_min_sub_min_le_max a y a x
  rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.mpr hxy),
    max_eq_right (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

private theorem max_move_le {a x y : ℝ} (hxy : x ≤ y) :
    max y a - max x a ≤ y-x := by
  have h := max_sub_max_le_max y a x a
  rwa [sub_self, max_eq_left (sub_nonneg.mpr hxy)] at h

private theorem positiveSlope_clipped {F : ℝ} (hF : 1 ≤ F) (u : ℝ) :
    positiveSlope F u = max (Real.exp (min (Real.log F) u) - 1) 0 := by
  have hp := zero_lt_one.trans_le hF
  unfold positiveSlope
  rcases le_total (Real.log F) u with h | h
  · rw [min_eq_left h, Real.exp_log hp, max_eq_left (sub_nonneg.mpr hF)]
    exact min_eq_left ((sub_le_sub ((Real.log_le_iff_le_exp hp).mp h) le_rfl).trans
      (le_max_left _ _))
  · rw [min_eq_right h]
    exact min_eq_right (max_le (sub_le_sub ((Real.le_log_iff_exp_le hp).mp h) le_rfl)
      (sub_nonneg.mpr hF))

/-- The full clipped slope is Lipschitz, including the two transition points. -/
theorem positiveSlope_growth {F : ℝ} (hF : 1 ≤ F) (huv : u ≤ v) :
    positiveSlope F v - positiveSlope F u ≤ F*(v-u) := by
  rw [positiveSlope_clipped hF v, positiveSlope_clipped hF u]
  let x := min (Real.log F) u
  let y := min (Real.log F) v
  have hxy : x ≤ y := min_le_min le_rfl huv
  have hyF : Real.exp y ≤ F :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans_le hF)).mp (min_le_left _ _)
  apply (max_move_le (sub_le_sub (Real.exp_le_exp.mpr hxy) le_rfl)).trans
  have h := Real.add_one_le_exp (x-y)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos y)] at h
  have h' : Real.exp y * (y-x) ≤ F*(v-u) :=
    mul_le_mul hyF (min_move_le huv) (sub_nonneg.mpr hxy) (zero_le_one.trans hF)
  change (Real.exp y - 1) - (Real.exp x - 1) ≤ _
  linarith only [h, h']

private theorem scaled_deriv (hr : 9 ≤ r) (t : ℝ) :
    HasDerivAt (fun x => r*positivePrice 1.377 (x/r)) (positiveSlope 1.377 (t/r)) t := by
  have hr' := mid_r_pos hr
  have h := (positivePrice_hasDerivAt (by norm_num : (1:ℝ) ≤ 1.377) (t/r)).comp t
    ((hasDerivAt_id' t).div_const r)
  convert h.const_mul r using 1
  · rfl
  · field_simp

private theorem scaled_growth (hr : 9 ≤ r) (huv : u ≤ v) :
    positiveSlope 1.377 (v/r) - positiveSlope 1.377 (u/r) ≤ 0.153*(v-u) := by
  have hr' := mid_r_pos hr
  refine (positiveSlope_growth (by norm_num)
    (div_le_div_of_nonneg_right huv hr'.le)).trans ?_
  rw [← sub_div, ← mul_div_assoc, div_le_iff₀ hr']
  linarith only [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr huv)]

private theorem quadratic_growth (huv : u ≤ v) :
    negativeSlope 0.377 0.21 (1/0.153) v - negativeSlope 0.377 0.21 (1/0.153) u ≤
      0.153*(v-u) := by
  have h : (u-0.21)/(1/0.153) ≤ (v-0.21)/(1/0.153) :=
    div_le_div_of_nonneg_right (sub_le_sub huv le_rfl) (by norm_num)
  exact ((min_move_le (max_le_max h le_rfl)).trans (max_move_le h)).trans_eq (by ring)

private theorem mid_quadratic_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => 0.153*x^2/2) (0.153*t) t := by
  convert (((hasDerivAt_id' t).pow 2).const_mul 0.153).div_const 2 using 1
  ring

private theorem mid_concave_of_growth {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ ⦃x y⦄, x ≤ y → g y - g x ≤ 0.153*(y-x)) :
    ConcaveOn ℝ univ (fun x => f x - 0.153*x^2/2) := by
  have h (x : ℝ) : HasDerivAt (fun y => f y - 0.153*y^2/2) (g x - 0.153*x) x :=
    (hd x).sub (mid_quadratic_deriv x)
  apply Antitone.concaveOn_univ_of_deriv (fun x => (h x).differentiableAt)
  intro x y hxy
  rw [(h x).deriv, (h y).deriv]
  linarith only [hg hxy]

/-- Taking a minimum of the two concave functions retains concavity across
every switch. In particular the assertion is global, not piecewise. -/
theorem midB_semiconcave (hr : 9 ≤ r) :
    ConcaveOn ℝ univ (fun t => midB r t - 0.153*t^2/2) := by
  have h₁ := mid_concave_of_growth
    (negativePrice_hasDerivAt (by norm_num : (0:ℝ) ≤ 0.377)
      (by norm_num : (0:ℝ) < 1/0.153) 0.21) (fun _ _ h => quadratic_growth h)
  have h₂ := mid_concave_of_growth (scaled_deriv hr) (fun _ _ h => scaled_growth hr h)
  simp_rw [midB, ← min_sub_sub_right]
  exact h₁.inf h₂

theorem midB_le_exp (_hr : 9 ≤ r) (t : ℝ) :
    midB r t ≤ Real.exp t - 1 - t :=
  (min_le_left _ _).trans (negativePrice_le_exp (by norm_num) (by norm_num) (by norm_num) t)

private def midRemainder (r x : ℝ) := 0.153*x^2/2 - midB r x

private theorem midRemainder_convex (hr : 9 ≤ r) : ConvexOn ℝ univ (midRemainder r) := by
  simpa only [Pi.neg_def, neg_sub] using! (midB_semiconcave hr).neg

private theorem midB_diff_of_remainder {s : Set ℝ}
    (hd : DifferentiableWithinAt ℝ (midRemainder r) s t) :
    DifferentiableWithinAt ℝ (midB r) s t := by
  have h := (mid_quadratic_deriv t).differentiableAt.differentiableWithinAt.fun_sub hd
  simpa only [midRemainder, sub_sub_cancel] using h

theorem midB_hasLeftDeriv (hr : 9 ≤ r) (t : ℝ) :
    HasDerivWithinAt (midB r) (derivWithin (midB r) (Iio t) t) (Iio t) t :=
  (midB_diff_of_remainder ((midRemainder_convex hr).differentiableWithinAt_Iio_of_mem_interior
    (by simp))).hasDerivWithinAt

theorem midB_hasRightDeriv (hr : 9 ≤ r) (t : ℝ) :
    HasDerivWithinAt (midB r) (derivWithin (midB r) (Ioi t) t) (Ioi t) t :=
  (midB_diff_of_remainder ((midRemainder_convex hr).differentiableWithinAt_Ioi_of_mem_interior
    (by simp))).hasDerivWithinAt

private theorem mid_left (hr : 9 ≤ r) (t : ℝ) :
    derivWithin (midRemainder r) (Iio t) t =
      0.153*t - derivWithin (midB r) (Iio t) t :=
  ((mid_quadratic_deriv t).hasDerivWithinAt.sub (midB_hasLeftDeriv hr t)).derivWithin
    (uniqueDiffWithinAt_Iio t)

private theorem mid_right (hr : 9 ≤ r) (t : ℝ) :
    derivWithin (midRemainder r) (Ioi t) t =
      0.153*t - derivWithin (midB r) (Ioi t) t :=
  ((mid_quadratic_deriv t).hasDerivWithinAt.sub (midB_hasRightDeriv hr t)).derivWithin
    (uniqueDiffWithinAt_Ioi t)

private theorem mid_left_zero (hr : 9 ≤ r) (ht : t ≤ 0.21) :
    derivWithin (midB r) (Iio t) t = 0 := by
  have h : HasDerivWithinAt (midB r) 0 (Iio t) t :=
    ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt).congr
      (fun _ hx => midB_zero hr ((mem_Iio.mp hx).le.trans ht)) (midB_zero hr ht)
  exact h.derivWithin (uniqueDiffWithinAt_Iio t)

/-- A finite curvature bound and the initial flat interval imply the sharper
first-layer estimate. No assumption on the number of switches is used. -/
theorem midB_one_sided (hr : 9 ≤ r) (t : ℝ) :
    0 ≤ derivWithin (midB r) (Ioi t) t ∧
    derivWithin (midB r) (Ioi t) t ≤ derivWithin (midB r) (Iio t) t ∧
    derivWithin (midB r) (Iio t) t ≤ min 0.377 (0.153 * max (t-0.21) 0) := by
  refine ⟨((midB_mono hr).monotoneOn _).derivWithin_nonneg, ?_, le_min ?_ ?_⟩
  · have h := (midRemainder_convex hr).leftDeriv_le_rightDeriv_of_mem_interior
      (x := t) (by simp)
    rw [mid_left hr, mid_right hr] at h
    linarith only [h]
  · have hm : Monotone (fun x => 0.377*x - midB r x) := by
      intro x y hxy
      linarith only [midB_slope_le hr hxy]
    have hl : 0 ≤ derivWithin (fun x => 0.377*x - midB r x) (Iio t) t :=
      (hm.monotoneOn _).derivWithin_nonneg
    have hd := (((hasDerivAt_id' t).const_mul 0.377).hasDerivWithinAt.sub
      (midB_hasLeftDeriv hr t)).derivWithin (uniqueDiffWithinAt_Iio t)
    change 0 ≤ derivWithin ((fun x => 0.377*x) - midB r) (Iio t) t at hl
    rw [hd] at hl
    linarith only [hl]
  · rcases le_total t 0.21 with ht | ht
    · rw [mid_left_zero hr ht, max_eq_right (sub_nonpos.mpr ht), mul_zero]
    · have hm := (midRemainder_convex hr).monotoneOn_leftDeriv (by simp) (by simp) ht
      dsimp only at hm
      rw [mid_left hr, mid_left hr, mid_left_zero hr (le_refl 0.21)] at hm
      rw [max_eq_left (sub_nonneg.mpr ht)]
      linarith only [hm]

end JointEntropy
end
