import JointEntropy.HexGeoDefs

/-! The two unbounded variables in six-small-geometry.md §2. For the
negative-label branch first discard the large-y tail, then clip t at 3.
The positive-label branch does not depend on t at all. -/
open Real Set
namespace JointEntropy.Hex.Eval

variable {n R m u y t T : ℝ}

private theorem cut_slope : 1 ≤ sixNegativeSlope 3 := by
  have hlog : 4*log 2 ≤ 3 := by linarith only [log_two_lt_d9]
  have hlast := sixT₁_bounds.2.trans_le hlog
  rw [sixNegativeSlope, ite_eq_right (by norm_num : ¬ (3:ℝ) ≤ 0),
    ite_eq_right (by norm_num : ¬ (3:ℝ) ≤ 1),
    ite_eq_right (sixT₁_bounds.1.trans hlast).not_ge,
    ite_eq_right hlast.not_ge, sixEnvelopeSlope]
  refine le_min (by norm_num) (le_max_of_le_right ?_)
  rw [le_sub_iff_add_le, one_add_one_eq_two]
  exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp
    (le_min (by linarith only [hlog]) (by linarith only [hlog]))

/-- The linear reward past 3 is covered by the unweighted price alone. -/
private theorem tail_linear (hr : R ≤ 2) (ht : 3 ≤ t) :
    (R-1)*t-sixNegative t ≤ (R-1)*3-sixNegative 3 := by
  rcases ht.eq_or_lt with rfl | ht
  · exact le_rfl
  have h := cut_slope.trans
    (sixNegative_convex.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) ht (sixNegative_deriv 3))
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht)] at h
  linarith only [h, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ht.le)]

/-- A single nonnegative shift is used for both negative prices.
The n-weighted difference is nondecreasing by convexity. -/
private theorem shifted_increment (hT : 0 ≤ T) :
    Monotone fun t => sixNegative t - sixNegative (t-T) := by
  have hd (x : ℝ) : HasDerivAt (fun t => sixNegative t - sixNegative (t-T))
      (sixNegativeSlope x - sixNegativeSlope (x-T)) x := by
    simpa only [Function.comp_def, mul_one] using
      (sixNegative_deriv x).fun_sub ((sixNegative_deriv (x-T)).comp x
        ((hasDerivAt_id' x).sub_const T))
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact sub_nonneg.mpr (slope_mono (sub_le_self x hT))

private theorem neg_end (ht : T ≤ t) :
    sixP sixNegative (T-t) = -sixNegative (t-T) := by
  rw [sixP, positivePrice, ite_eq_left (sub_nonpos.mpr ht), neg_sub, zero_sub]

theorem geo_shift_nonneg (hu : 0 ≤ u) (hy : 0 ≤ y) : 0 ≤ shift y u := by
  have hδ : 0 ≤ 0.157+u := by positivity
  unfold shift
  linarith only [hy, mul_le_of_le_one_left hδ (exp_le_one_iff.mpr (neg_nonpos.mpr hy))]

theorem geo_shift_mem (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : y ∈ Icc (0:ℝ) 2) :
    shift y u ∈ Icc (0:ℝ) 3 := by
  refine ⟨geo_shift_nonneg hu.1 hy.1, ?_⟩
  have hδ : 0 ≤ 0.157+u := by linarith only [hu.1]
  unfold shift
  linarith only [hu.2,hy.2,mul_nonneg (exp_pos (-y)).le hδ]

private theorem clip_negative (hn : 0 ≤ n) (hr : R ≤ 2)
    (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : y ∈ Icc (0:ℝ) 2) (t : ℝ) :
    neg n R u y t ≤ neg n R u y (min t 3) := by
  rcases le_total t 3 with ht | ht
  · rw [min_eq_left ht]
  obtain ⟨h0, h3⟩ := geo_shift_mem hu hy
  rw [min_eq_right ht]
  unfold neg
  dsimp only
  rw [neg_end (h3.trans ht), neg_end h3]
  linarith only [tail_linear hr ht, mul_le_mul_of_nonneg_left (shifted_increment h0 ht) hn]

private theorem nonpos_drop (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : 2 ≤ y) :
    sixD u y T ≤ 0 := by
  have hδ : 0 ≤ 0.157+u := by linarith only [hu.1]
  unfold sixD
  exact sub_nonpos.mpr ((show (1+0.157+u)*1.0472-y ≤ 0 by linarith only [hu.2, hy]).trans
    (mul_nonneg (by positivity) (le_max_left _ _)))

private theorem tail_negative (hn : 0 ≤ n) (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : 2 ≤ y) :
    neg n R u y t ≤ neg 0 R u 0 t := by
  have hT := geo_shift_nonneg hu.1 (by linarith only [hy] : 0 ≤ y)
  have h : -sixNegative t ≤ sixP sixNegative (shift y u - t) := by
    rw [sixP, neg_sub]
    have ha := positivePrice_nonneg (by norm_num : (1:ℝ) ≤ 2.0472) (shift y u - t)
    linarith only [sixNegative_mono (sub_le_self t hT),ha]
  unfold neg
  dsimp only
  linarith only [mul_nonpos_of_nonneg_of_nonpos hn (nonpos_drop (T := shift y u) hu hy),
    mul_le_mul_of_nonneg_left h hn]

private theorem tail_positive (hn : 0 ≤ n) (hr : R ≤ 1) (hm : m ∈ Icc 0 M)
    (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : 2 ≤ y) :
    pos n R m u y ≤ pos 0 R m u 0 := by
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hJ : 0 ≤ J m (shift y u) := by
    unfold J
    exact add_nonneg (mul_nonneg hm.1 (geo_shift_nonneg hu.1 hy0))
      (mul_nonneg (sub_nonneg.mpr ((div_le_one (by norm_num [M] : 0 < M)).mpr hm.2))
        (positivePrice_nonneg (by norm_num [F]) _))
  unfold pos
  dsimp only
  linarith only [mul_nonpos_of_nonneg_of_nonpos hn (nonpos_drop (T := shift y u) hu hy),
    mul_nonneg hn hJ, mul_nonneg (add_nonneg (sub_nonneg.mpr hr) hm.1) hy0]

/-- The two bounded certificates suffice on the entire half-lines. No lower
bound on t is imposed for the positive branch. -/
theorem plot_bound {positive : Bool} {n R m u y t B : ℝ}
    (hn : 0 ≤ n) (hR : R ∈ Icc (0:ℝ) 2) (hr : positive = true → R ≤ 1)
    (hm : m ∈ Icc 0 M) (hu : u ∈ Icc 0 0.6932) (hy : 0 ≤ y) (ht : positive = false → 0 ≤ t)
    (h : ∀ y ∈ Icc (0:ℝ) 2, ∀ t ∈ Icc (0:ℝ) 3, plot positive n R m u y t ≤ B)
    (h0 : ∀ t ∈ Icc (0:ℝ) 3, plot positive 0 R m u 0 t ≤ B) :
    plot positive n R m u y t ≤ B := by
  cases positive with
  | true =>
    rcases le_total y 2 with h2 | h2
    · exact h y ⟨hy,h2⟩ 0 (by norm_num)
    · exact (tail_positive hn (hr rfl) hm hu h2).trans (h0 0 (by norm_num))
  | false =>
    have hcut : min t 3 ∈ Icc (0:ℝ) 3 := ⟨le_min (ht rfl) (by norm_num), min_le_right _ _⟩
    rcases le_total y 2 with h2 | h2
    · exact (clip_negative hn hR.2 hu ⟨hy,h2⟩ t).trans (h _ ⟨hy,h2⟩ _ hcut)
    · exact (tail_negative hn hu h2).trans ((clip_negative le_rfl hR.2 hu
        (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2) t).trans (h0 _ hcut))

end JointEntropy.Hex.Eval
