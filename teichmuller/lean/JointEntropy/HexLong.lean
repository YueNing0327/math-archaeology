import JointEntropy.HexLongNodes
import JointEntropy.MidChord

/-!
# six-normal.md §3: strict estimate on long terminal lines

Keep the same affine competitor throughout each certified interval.
The perspective term is then concave by the general MidChord lemma with
constant derivative. Thus only the kernel contributes to the chord loss.
-/
noncomputable section
open Set
namespace JointEntropy.Hex

variable {P x v a p : ℝ}

private theorem six_tangent (s t : ℝ) :
    sixNegative s + sixNegativeSlope s * (t-s) ≤ sixNegative t := by
  have hd := sixNegative_deriv s
  rcases lt_trichotomy t s with h | h | h
  · have hs := sixNegative_convex.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := sixNegative_convex.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- The support point lies on the quadratic piece, including either join.
Convexity extends the supporting line to all arguments, even across the
exponential pieces. Only the intercept uses the rational lower bound on K₁. -/
theorem supportLine_le (ha : a ∈ Icc (0:ℝ) 0.245) (t : ℝ) :
    supportLine a t ≤ sixNegative t := by
  let s := 1 + a/sixK₁
  have h₁ : 1 ≤ s := le_add_of_nonneg_right (div_nonneg ha.1 sixK_pos.le)
  have h₂ : s ≤ sixA := add_le_add_right
    (div_le_div_of_nonneg_right (by linarith only [ha.2]) sixK_pos.le) _
  have h0 : ¬s ≤ 0 := (zero_lt_one.trans_le h₁).not_ge
  have he : sixNegative s = sixB1 s ∧ sixNegativeSlope s = 0.29+sixK₁*(s-1) := by
    rw [sixNegative, sixNegativeSlope, ite_eq_right h0, ite_eq_right h0]
    rcases h₁.eq_or_lt with h | h
    · rw [← h, ite_eq_left le_rfl, ite_eq_left le_rfl, sixB_initial_join]
      norm_num
    · rw [ite_eq_right h.not_ge, ite_eq_right h.not_ge, ite_eq_left h₂, ite_eq_left h₂]
      exact ⟨rfl,rfl⟩
  have ht := six_tangent s t
  rw [he.1, he.2] at ht
  have hid : sixB1 s + (0.29+sixK₁*(s-1))*(t-s) =
      0.35/3-0.06/4 + (0.29+a)*(t-1) - a^2/(2*sixK₁) := by
    unfold s sixB1
    have hk := sixK_pos
    field_simp
    ring
  rw [hid] at ht
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg a)
    (by norm_num : (0:ℝ) < 2*0.518) (mul_le_mul_of_nonneg_left sixK_bounds.1.le
      (by norm_num))) _) ht

private lemma long_kernel_curvature (hP : P ∈ Icc (7:ℝ) 7.916331)
    (hx : x ∈ Icc (0.18:ℝ) 0.6) : (P^2-1)*(1-x)^(P-1) - 20 ≤ 0 := by
  have hpow : (1-x)^(P-1) ≤ (0.82:ℝ)^6 := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (show 0 < 1-x by linarith only [hx.2]) (by linarith only [hx.1])
      (show (6:ℝ) ≤ P-1 by linarith only [hP.1])
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by linarith only [hx.2]) (by linarith only [hx.1]) _)
  have hP2 : P^2-1 ≤ (7.916331:ℝ)^2-1 :=
    sub_le_sub (pow_le_pow_left₀ (by linarith only [hP.1]) hP.2 _) le_rfl
  exact sub_nonpos.mpr ((mul_le_mul hP2 hpow
    (Real.rpow_nonneg (by linarith only [hx.2]) _) (by norm_num)).trans (by norm_num))

private lemma long_kernel_concave (hP : P ∈ Icc (7:ℝ) 7.916331) :
    ConcaveOn ℝ (Icc (0.18:ℝ) 0.6) (fun x => -kernel P x - 10*x^2) := by
  let f := fun x : ℝ => (1-1/P)*((1-x)^(P+1) - (1-x)) - 10*x^2
  let f' := fun x : ℝ => (1-1/P)*(1-(P+1)*(1-x)^P) - 20*x
  let f'' := fun x : ℝ => (P^2-1)*(1-x)^(P-1) - 20
  have hp : 0 < P := by linarith only [hP.1]
  have h1 (x : ℝ) (hx : x ∈ Icc (0.18:ℝ) 0.6) : HasDerivAt f (f' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := hd.const_sub 1
    convert ((((h.rpow_const (p := P+1) (Or.inl hx0.ne')).sub h).const_mul
      (1-1/P)).sub ((hd.pow 2).const_mul 10)) using 1
    simp only [f', add_sub_cancel_right]
    ring
  have h2 (x : ℝ) (hx : x ∈ Icc (0.18:ℝ) 0.6) : HasDerivAt f' (f'' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := (hd.const_sub 1).rpow_const (p := P) (Or.inl hx0.ne')
    convert ((((h.const_mul (P+1)).const_sub 1).const_mul (1-1/P)).sub
      (hd.const_mul 20)) using 1
    unfold f''
    field_simp
    ring
  have hc : ConcaveOn ℝ (Icc (0.18:ℝ) 0.6) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc _ _)
      (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (h2 x (interior_subset hx)).hasDerivWithinAt)
      (fun _ hx => long_kernel_curvature hP (interior_subset hx))
  refine hc.congr ?_
  intro x hx
  have hx0 : 0 < 1-x := by linarith only [hx.2]
  unfold f kernel
  rw [Real.rpow_add_one hx0.ne']
  ring

private lemma gap_concave (ha : 0 ≤ a) :
    ConcaveOn ℝ (Icc (0.18:ℝ) 0.6) (fun x => affineGap a x - 10*x^2) := by
  let g := supportLine a
  have hd (t : ℝ) : HasDerivAt g (0.29+a) t := by
    simpa only [mul_one] using!
      (((((hasDerivAt_id' t).sub_const 1).const_mul (0.29+a)).const_add
        (0.35/3-0.06/4)).sub_const (a^2/(2*0.518)))
  have he {x : ℝ} (hx : x ∈ Icc (0.18:ℝ) 0.6) :
      -Real.log x + -0.157 + 0.157/x = longTime x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    unfold longTime
    field_simp
    ring
  have ht (x : ℝ) (hx : x ∈ Icc (0.18:ℝ) 0.6) :
      0 < x ∧ 0.157 ≤ x ∧ 0 ≤ -Real.log x + -0.157 + 0.157/x := by
    rw [he hx]
    exact ⟨by linarith only [hx.1], by linarith only [hx.1],
      add_nonneg (neg_nonneg.mpr
        (Real.log_nonpos (by linarith only [hx.1]) (by linarith only [hx.2])))
        (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hx.2]))
          (by linarith only [hx.1]))⟩
  have hc := growth_perspective_concave (D := fun _ => 0.29+a) (convex_Icc _ _)
    (by norm_num) ht hd (fun _ _ => add_nonneg (by norm_num) ha) (fun _ _ _ h => by linarith only [h])
  apply (hc.add (long_kernel_concave (P := 7.916331) (by norm_num))).congr
  intro x hx
  rw [Pi.add_apply, he hx]
  unfold affineGap g
  ring

/-- The explicit uniform reserve in six-normal.md §3, proved for
the affine lower envelope and hence also for the optimal price. -/
theorem long_middle_margin (hv : v ∈ Icc (0.18:ℝ) 0.6) :
    ∃ a ∈ Icc (0:ℝ) 0.245, 1/5000 < affineGap a v := by
  obtain ⟨a,l,r,ha,hl,hr,hv',h₁,h₂⟩ := LongCert.cover hv
  have hc : ConcaveOn ℝ (Icc (0.18:ℝ) 0.6) (fun u => 10*(l+r)*u) :=
    (concaveOn_id (convex_Icc _ _)).smul (c := 10*(l+r)) (by linarith only [hl.1, hr.1])
  have h := ((gap_concave ha.1).add hc).min_le_of_mem_Icc hl hr hv'
  simp only [Pi.add_apply] at h
  have hm : 1/5000+2.5*(r-l)^2+10*l*r < affineGap a v-10*v^2+10*(l+r)*v :=
    lt_of_lt_of_le (lt_min (by linarith only [h₁]) (by linarith only [h₂])) h
  exact ⟨a, ha, by linarith only [hm, sq_nonneg (2*v-l-r)]⟩

/-- The affine lower bound is strict, including at the endpoints of
the checked pieces. -/
theorem long_middle (hv : v ∈ Icc (0.18:ℝ) 0.6) :
    ∃ a ∈ Icc (0:ℝ) 0.245,
      heightFactor 7.916331 v < longTime v + supportLine a (longTime v) := by
  obtain ⟨a, ha, hm⟩ := long_middle_margin hv
  have hgap : 0 < affineGap a v := by linarith only [hm]
  have hv0 : 0 < v := by linarith only [hv.1]
  have he : v * heightFactor 7.916331 v = kernel 7.916331 v := by
    unfold heightFactor kernel
    field_simp
  refine ⟨a, ha, lt_of_mul_lt_mul_left ?_ hv0.le⟩
  rw [he]
  exact sub_pos.mp hgap

/-- The half-width cutoff of the higher-dimensional branches is not
valid here. Interpolate entropy from 3/5 instead. -/
private theorem beyond_three_fifths (hv : v ∈ Ico (0.6:ℝ) 1) :
    heightFactor 7.916331 v < longTime v := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have hH : 0.3 ≤ H 0.6 := by
    unfold H Real.negMulLog
    rw [show (0.6:ℝ) = 3/5 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    linarith only [Real.log_three_lt_d9, Real.log_five_gt_d9]
  have hcoeff : 0 ≤ 2.5*(1-v) := by linarith only [hv.2]
  have hw := H_concave.2 (show (0.6 : ℝ) ∈ Ici 0 by norm_num)
    (mem_Ici.mpr zero_le_one) hcoeff
    (show 0 ≤ 2.5*v-1.5 by linarith only [hv.1]) (by ring)
  simp only [smul_eq_mul, H_one, mul_zero, add_zero, mul_one,
    show 2.5*(1-v)*0.6+(2.5*v-1.5)=v by ring] at hw
  have hh : 3/4*(1-v) ≤ H v := by
    linarith only [hw, mul_le_mul_of_nonneg_left hH hcoeff]
  unfold H Real.negMulLog at hh
  have hγ : (1:ℝ)-1/7.916331 < 3/4 + 0.157 := by norm_num
  have h₁ := sub_pos.mpr hv.2
  unfold heightFactor longTime
  refine (mul_le_of_le_one_right (div_nonneg (mul_nonneg (by norm_num) h₁.le) hv0.le)
    (sub_le_self _ (Real.rpow_nonneg h₁.le 7.916331))).trans_lt ?_
  rw [← sub_lt_iff_lt_add, ← sub_div, div_lt_iff₀ hv0]
  linarith only [hh, mul_lt_mul_of_pos_right hγ h₁]

/-- Strict on every nontrivial long terminal line. -/
theorem long_line_strict (hp : p ∈ Icc (1:ℝ) 7.916331) (hv : v ∈ Ioo (0:ℝ) 1)
    (hc : 0.157*(1-v)/v ≤ Real.log 2) :
    heightFactor p v < (-Real.log v+0.157*(1-v)/v) +
      sixNegative (-Real.log v+0.157*(1-v)/v) := by
  refine (Teichmuller.heightFactor_mono hp.1 hp.2 ⟨hv.1, hv.2.le⟩).trans_lt ?_
  rcases le_total 0.6 v with h | h
  · exact (beyond_three_fifths ⟨h,hv.2⟩).trans_le
      (le_add_of_nonneg_right (sixNegative_nonneg _))
  have hl : 0.18 ≤ v := by
    linarith only [(div_le_iff₀ hv.1).mp hc,
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hv.1.le]
  obtain ⟨a, ha, hm⟩ := long_middle ⟨hl, h⟩
  exact hm.trans_le (add_le_add le_rfl (supportLine_le ha _))

theorem long_line (hp : p ∈ Icc (1:ℝ) 7.916331) (hv : v ∈ Ioc (0:ℝ) 1)
    (hc : 0.157*(1-v)/v ≤ Real.log 2) :
    heightFactor p v ≤ (-Real.log v+0.157*(1-v)/v) +
      sixNegative (-Real.log v+0.157*(1-v)/v) := by
  rcases hv.2.eq_or_lt with h | h
  · subst v
    simp [heightFactor, sixNegative_of_nonpos le_rfl]
  exact (long_line_strict hp ⟨hv.1,h⟩ hc).le

end JointEntropy.Hex

