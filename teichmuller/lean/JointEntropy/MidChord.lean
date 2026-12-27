import JointEntropy.MidNodeDefs
import JointEntropy.MidPrice
import JointEntropy.RectThreshold
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic interpolation for unified_mid.md §1

A first-derivative comparison handles the nonsmooth curvature of the
clipped quadratic. The only second derivative used is that of the explicit
power kernel. The final chord estimate is uniform between the grid points.
-/

noncomputable section
namespace JointEntropy
open Set

variable {Q D : ℝ → ℝ} {x y a d P v k : ℝ}

/-- An inverse-width increment is bounded by the logarithmic increment. -/
private lemma inverse_increment (hx : 0 < x) (hxy : x < y) (hd : 0 ≤ d) (hdx : d ≤ x) :
    0 ≤ d/x - d/y ∧ d/x - d/y ≤ Real.log y - Real.log x := by
  have hy := hx.trans hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left hd hx hxy.le), ?_⟩
  calc
    _ = (d/x)*(1-x/y) := by field_simp
    _ ≤ 1-x/y := mul_le_of_le_one_left
      (sub_nonneg.mpr ((div_le_one hy).mpr hxy.le)) ((div_le_one hx).mpr hdx)
    _ ≤ _ := by linarith only [hlog]

private lemma perspective_deriv (hdQ : ∀ t, HasDerivAt Q (D t) t)
    (a d : ℝ) (hx : 0 < x) :
    let t := fun u : ℝ => -Real.log u + a + d/u
    HasDerivAt (fun u => u*(t u + Q (t u)))
      (t x + Q (t x) - (1+d/x)*(1+D (t x))) x := by
  intro t
  have ht : HasDerivAt t (-(1+d/x)/x) x := by
    have h := (((Real.hasDerivAt_log hx.ne').neg).add_const a).add
      ((hasDerivAt_const x d).div (hasDerivAt_id' x) hx.ne')
    convert h using 1
    field_simp
    ring
  convert (hasDerivAt_id' x).mul (ht.add ((hdQ (t x)).comp x ht)) using 1
  · rfl
  · simp only [Pi.add_apply, Function.comp_apply]
    field_simp
    ring

/-- The price need not have a second derivative at the two junctions.
Insert the mean-value slope between the two endpoint slopes and use only
the one-sided growth bound on each intervening subinterval. -/
theorem growth_perspective_concave {S : Set ℝ} (hS : Convex ℝ S)
    (hd : 0 ≤ d) (hpos : ∀ x ∈ S, 0 < x ∧ d ≤ x ∧ 0 ≤ -Real.log x + a + d/x)
    (hdQ : ∀ t, HasDerivAt Q (D t) t) (hD : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → D t - D s ≤ 0.153*(t-s)) :
    ConcaveOn ℝ S (fun x => x*((-Real.log x + a + d/x) + Q (-Real.log x + a + d/x))) := by
  let t := fun u : ℝ => -Real.log u + a + d/u
  have hf (x : ℝ) (hx : x ∈ S) := perspective_deriv hdQ a d (hpos x hx).1
  apply AntitoneOn.concaveOn_of_deriv hS
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  obtain ⟨hx0, hdx, _⟩ := hpos x hx'
  obtain ⟨hy0, hdy, hty⟩ := hpos y hy'
  have hlog := Real.log_lt_log hx0 hxy
  obtain ⟨hinc, hinc'⟩ := inverse_increment hx0 hxy hd hdx
  have htx : t y < t x := by unfold t; linarith only [hlog, hinc]
  have hdiff : t x - t y ≤ 2*(Real.log y - Real.log x) := by
    unfold t
    linarith only [hinc']
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope Q D htx
    (fun w _ => (hdQ w).continuousAt.continuousWithinAt) (fun w _ => hdQ w)
  rw [eq_div_iff (sub_pos.mpr htx).ne'] at heq
  have hz0 : 0 ≤ z := le_trans hty hz.1.le
  have hdx' := mul_le_mul (hg z (t x) hz0 hz.2.le)
    (show 1+d/x ≤ 2 by linarith only [(div_le_one hx0).mpr hdx])
    (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hz.2.le))
  have hdy' := mul_le_mul (hg (t y) z hty hz.1.le)
    (show 1+d/y ≤ 2 by linarith only [(div_le_one hy0).mpr hdy])
    (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hz.1.le))
  have hzlog : 0 ≤ D z * (Real.log y - Real.log x) :=
    mul_nonneg (hD z hz0) (sub_nonneg.mpr hlog.le)
  have hid : t x - t y = (Real.log y - Real.log x) + (d/x - d/y) := by unfold t; ring
  have hzid := congrArg (fun s => D z*s) hid
  rw [(hf x hx').deriv, (hf y hy').deriv]
  change t y + Q (t y) - (1+d/y)*(1+D (t y)) ≤ t x + Q (t x) - (1+d/x)*(1+D (t x))
  linarith only [hlog, hdiff, heq, hdx', hdy', hzlog, hid, hzid]

private lemma mid_kernel_curvature (hP : P ∈ Icc (5:ℝ) 6.07)
    (hx : x ∈ Icc (0.19:ℝ) 0.5) : (P^2-1)*(1-x)^(P-1) - 16 ≤ 0 := by
  have hpow : (1-x)^(P-1) ≤ (0.81:ℝ)^4 := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (show 0 < 1-x by linarith only [hx.2]) (by linarith only [hx.1])
      (show (4:ℝ) ≤ P-1 by linarith only [hP.1])
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by linarith only [hx.2]) (by linarith only [hx.1]) _)
  have hP2 : P^2-1 ≤ (6.07:ℝ)^2-1 :=
    sub_le_sub (pow_le_pow_left₀ (by linarith only [hP.1]) hP.2 _) le_rfl
  exact sub_nonpos.mpr ((mul_le_mul hP2 hpow
    (Real.rpow_nonneg (by linarith only [hx.2]) _) (by norm_num)).trans (by norm_num))

private lemma mid_kernel_concave (hP : P ∈ Icc (5:ℝ) 6.07) :
    ConcaveOn ℝ (Icc (0.19:ℝ) 0.5) (fun x => -kernel P x - 8*x^2) := by
  let f := fun x : ℝ => (1-1/P)*((1-x)^(P+1) - (1-x)) - 8*x^2
  let f' := fun x : ℝ => (1-1/P)*(1-(P+1)*(1-x)^P) - 16*x
  let f'' := fun x : ℝ => (P^2-1)*(1-x)^(P-1) - 16
  have hp : 0 < P := by linarith only [hP.1]
  have h1 (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.5) : HasDerivAt f (f' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := hd.const_sub 1
    convert ((((h.rpow_const (p := P+1) (Or.inl hx0.ne')).sub h).const_mul
      (1-1/P)).sub ((hd.pow 2).const_mul 8)) using 1
    simp only [f', add_sub_cancel_right]
    ring
  have h2 (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.5) : HasDerivAt f' (f'' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := (hd.const_sub 1).rpow_const (p := P) (Or.inl hx0.ne')
    convert ((((h.const_mul (P+1)).const_sub 1).const_mul (1-1/P)).sub
      (hd.const_mul 16)) using 1
    unfold f''
    field_simp
    ring
  have hc : ConcaveOn ℝ (Icc (0.19:ℝ) 0.5) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc _ _)
      (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (h2 x (interior_subset hx)).hasDerivWithinAt)
      (fun _ hx => mid_kernel_curvature hP (interior_subset hx))
  refine hc.congr ?_
  intro x hx
  have hx0 : 0 < 1-x := by linarith only [hx.2]
  unfold f kernel
  rw [Real.rpow_add_one hx0.ne']
  ring

/-- Bounds place the entire extended interval strictly inside the
unsaturated quadratic range, not just the grid points. -/
theorem midTime_bounds (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    midTime v ∈ Icc (0.21:ℝ) 2.54 := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have hlog := Real.log_le_sub_one_of_pos hv0
  have hd : 0 ≤ 0.173*(1-v)/v :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith only [hv.2])) hv0.le
  have hu : 0.173*(1-v)/v ≤ 0.74 := by
    rw [div_le_iff₀ hv0]
    linarith only [hv.1]
  have h := Real.log_le_log (inv_pos.mpr hv0)
    (show v⁻¹ ≤ 2*3 by rw [inv_le_iff_one_le_mul₀ hv0]; linarith only [hv.1])
  rw [Real.log_inv, Real.log_mul (by norm_num) (by norm_num)] at h
  unfold midTime
  exact ⟨by linarith only [hd, hlog, hv.2],
    by linarith only [hu, h, Real.log_two_lt_d9, Real.log_three_lt_d9]⟩

/-- The curvature inequality g'' ≤ 16 expressed without requiring a second
derivative at a price junction. No sign assumption on the value of Q is needed. -/
theorem mid_chord_concave (hP : P ∈ Icc (5:ℝ) 6.07)
    (hdQ : ∀ t, HasDerivAt Q (D t) t) (hD : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → D t - D s ≤ 0.153*(t-s)) :
    ConcaveOn ℝ (Icc (0.19:ℝ) 0.5)
      (fun x => x*(midTime x + Q (midTime x)) - kernel P x - 8*x^2) := by
  have htime {x : ℝ} (hx : x ∈ Icc (0.19:ℝ) 0.5) :
      -Real.log x + -0.173 + 0.173/x = midTime x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    unfold midTime
    field_simp
    ring
  have ht (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.5) :
      0 < x ∧ 0.173 ≤ x ∧ 0 ≤ -Real.log x + -0.173 + 0.173/x := by
    rw [htime hx]
    exact ⟨by linarith only [hx.1], by linarith only [hx.1],
      by linarith only [(midTime_bounds hx).1]⟩
  have hc := growth_perspective_concave (convex_Icc _ _) (by norm_num) ht hdQ hD hg
  apply (hc.add (mid_kernel_concave hP)).congr
  intro x hx
  rw [Pi.add_apply, htime hx]
  ring

private theorem chord_piece {f : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Icc (0.19:ℝ) 0.5) (fun u => f u - 8*u^2))
    (hx : x ∈ Icc (0.19:ℝ) 0.5) (hy : y ∈ Icc (0.19:ℝ) 0.5)
    (hxy : y-x = 0.01) (hv : v ∈ Icc x y)
    (hfx : 0.004 < f x) (hfy : 0.004 < f y) : 0.0038 < f v := by
  have ha : ConcaveOn ℝ (Icc (0.19:ℝ) 0.5) (fun u => 8*(x+y)*u) :=
    (concaveOn_id (convex_Icc _ _)).smul (c := 8*(x+y)) (by linarith only [hx.1, hy.1])
  have h := (hc.add ha).min_le_of_mem_Icc hx hy hv
  simp only [Pi.add_apply] at h
  have hl : 0.004+8*x*y < f v - 8*v^2 + 8*(x+y)*v :=
    lt_of_lt_of_le (lt_min (by linarith only [hfx]) (by linarith only [hfy])) h
  have he : (y-x)^2 = (0.01:ℝ)^2 := congrArg (fun z => z^2) hxy
  linarith only [hl, he, sq_nonneg (2*v-x-y)]

/-- Every point is within a consecutive grid cell, with endpoint loss
at most 8*(0.01)^2/4 = 0.0002. -/
theorem mid_chord (hP : P ∈ Icc (5:ℝ) 6.07)
    (hdQ : ∀ t, HasDerivAt Q (D t) t) (hD : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t)
    (hg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → D t - D s ≤ 0.153*(t-s))
    (hn : MidNodes P Q) (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    0.0038 < v * (midTime v + Q (midTime v)) - kernel P v := by
  let f := fun x => x * (midTime x + Q (midTime x)) - kernel P x
  rcases hv.2.eq_or_lt with h | h
  · have he : v = ((50:ℕ):ℝ)/100 := by rw [h]; norm_num
    rw [he]
    exact lt_trans (by norm_num : (0.0038:ℝ) < 0.004) (hn 50 (by decide) le_rfl)
  let j := ⌊100*v⌋₊
  have h0 : 0 ≤ 100*v := by linarith only [hv.1]
  have hj : 19 ≤ j := Nat.le_floor (by norm_num; linarith only [hv.1])
  have hj' : j < 50 := (Nat.floor_lt h0).mpr (by norm_num; linarith only [h])
  have hm (m : ℕ) (hl : 19 ≤ m) (hu : m ≤ 50) :
      (m:ℝ)/100 ∈ Icc (0.19:ℝ) 0.5 := by
    have hl' : (19:ℝ) ≤ m := by exact_mod_cast hl
    have hu' : (m:ℝ) ≤ 50 := by exact_mod_cast hu
    constructor <;> linarith only [hl', hu']
  refine chord_piece (f := f) (mid_chord_concave hP hdQ hD hg)
    (hm j hj hj'.le) (hm (j+1) (by omega) hj') ?_ ?_
    (hn j hj hj'.le) (hn (j+1) (by omega) hj')
  · push_cast
    ring
  · rw [mem_Icc, Nat.cast_add, Nat.cast_one]
    unfold j
    exact ⟨by linarith only [Nat.floor_le h0], by linarith only [Nat.lt_floor_add_one (100*v)]⟩

theorem mid_negative_growth {s t : ℝ} (hst : s ≤ t) :
    negativeSlope 0.377 0.21 (1/0.153) t - negativeSlope 0.377 0.21 (1/0.153) s ≤
      0.153*(t-s) := by
  let w := fun u : ℝ => (u-0.21)/(1/0.153)
  have h := abs_min_sub_min_le_max (0.377:ℝ) (max (w t) 0) 0.377 (max (w s) 0)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (max (w t) 0 - max (w s) 0))] at h
  have hw : w t - w s = 0.153*(t-s) := by unfold w; ring
  refine (le_abs_self _).trans (h.trans ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  rw [hw, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst))]

theorem mid_negative_eq (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    negativePrice 0.377 0.21 (1/0.153) (midTime v) = midD (midTime v) := by
  obtain ⟨hl, hu⟩ := midTime_bounds hv
  have h0 : 0 ≤ (midTime v-0.21)/(1/0.153) := by linarith only [hl]
  have h1 : (midTime v-0.21)/(1/0.153) ≤ 0.377 := by linarith only [hu]
  simp only [negativePrice, negativeSlope, max_eq_left h0, min_eq_right h1, midD]
  ring

/-- The node certificate uses the explicit shifted quadratic. The result is
for the clipped price itself. -/
theorem mid_chord_negative (hP : P ∈ Icc (5:ℝ) 6.07) (hn : MidNodes P midD)
    (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    0.0038 < v * (midTime v + negativePrice 0.377 0.21 (1/0.153) (midTime v)) -
      kernel P v := by
  refine mid_chord hP (negativePrice_hasDerivAt (by norm_num) (by norm_num) 0.21)
    (fun t _ => (negativeSlope_mem (by norm_num) _ _ t).1)
    (fun _ _ _ h => mid_negative_growth h) ?_ hv
  intro j hl hu
  have hl' : (19:ℝ) ≤ j := by exact_mod_cast hl
  have hu' : (j:ℝ) ≤ 50 := by exact_mod_cast hu
  rw [mid_negative_eq (show (j:ℝ)/100 ∈ Icc (0.19:ℝ) 0.5 by
    constructor <;> linarith only [hl', hu'])]
  exact hn j hl hu

/-- k=1/b with b ≥ 9, including k=0 for the unbounded group. -/
theorem mid_chord_quadratic (hP : P ∈ Icc (5:ℝ) 6.07) (hk : k ∈ Icc (0:ℝ) (1/9))
    (hn : MidNodes P (midQ k)) (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    0.0038 < v * (midTime v + midQ k (midTime v)) - kernel P v := by
  have hd (t : ℝ) : HasDerivAt (midQ k) (k*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul k).div_const 2 using 1
    · rfl
    · ring
  refine mid_chord hP hd (fun _ ht => mul_nonneg hk.1 ht) ?_ hn hv
  intro s t _ hst
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (hk.2.trans (by norm_num)) (sub_nonneg.mpr hst)

private lemma mid_quadratic_price {t r : ℝ} (hr : 9 ≤ r)
    (hk : k ≤ 1/r) (ht : t ∈ Icc (0.21:ℝ) 2.54) :
    midQ k t ≤ r * positivePrice 1.377 (t/r) := by
  have hr0 : 0 < r := by linarith only [hr]
  have ht0 : 0 < t := by linarith only [ht.1]
  have hx0 := div_pos ht0 hr0
  have hx : t/r ≤ Real.log 1.377 := by
    refine le_trans ((div_le_iff₀ hr0).mpr
      (by linarith only [hr, ht.2] : t ≤ 0.30*r)) ?_
    apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 1.377)).mpr
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlow := Real.sum_le_exp_of_nonneg hx0.le 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlow
  rw [positivePrice, ite_eq_right hx0.not_ge, ite_eq_left hx]
  calc
    midQ k t ≤ (1/r)*t^2/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (sq_nonneg t)) (by norm_num)
    _ = r*((t/r)^2/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlow]) hr0.le

/-- The actual middle-line estimate, with the same minimum of the two prices
as in the cycle comparison. The exponent need not be the table endpoint. -/
theorem mid_chord_price {p r : ℝ} (hr : 9 ≤ r) (hk : k ∈ Icc (0:ℝ) (1/r))
    (hp : p ∈ Icc (1:ℝ) P) (hP : P ∈ Icc (5:ℝ) 6.07)
    (hD : MidNodes P midD) (hQ : MidNodes P (midQ k))
    (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    heightFactor p v ≤ midTime v + midB r (midTime v) := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have hk' : k ∈ Icc (0:ℝ) (1/9) :=
    ⟨hk.1, hk.2.trans (one_div_le_one_div_of_le (by norm_num) hr)⟩
  have he : v * heightFactor P v = kernel P v := by
    unfold heightFactor kernel
    field_simp
  have transfer {q : ℝ} (h : 0.0038 < v*(midTime v + q) - kernel P v) :
      heightFactor P v ≤ midTime v + q := by
    apply le_of_mul_le_mul_left _ hv0
    linarith only [he, h]
  refine (Teichmuller.heightFactor_mono hp.1 hp.2
    ⟨hv0, by linarith only [hv.2]⟩).trans ?_
  rw [midB, add_min]
  exact le_min (transfer (mid_chord_negative hP hD hv))
    ((transfer (mid_chord_quadratic hP hk' hQ hv)).trans
      (add_le_add le_rfl (mid_quadratic_price hr hk.2 (midTime_bounds hv))))

end JointEntropy
end
