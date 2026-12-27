import JointEntropy.SeptLongNodes
import JointEntropy.SeptTariff
import JointEntropy.MidChord

/-!
# seven-normal.md §2: strict estimate on long terminal lines

Keep the same affine competitor throughout each certified interval.
The perspective term is then concave by the general MidChord lemma with
constant derivative. Thus only the kernel contributes to the chord loss.
-/
noncomputable section
open Set
namespace JointEntropy.Sept

variable {P x v a p q : ℝ}

private lemma long_kernel_curvature (hP : P ∈ Icc (7:ℝ) 7.141)
    (hx : x ∈ Icc (0.19:ℝ) 0.6) : (P^2-1)*(1-x)^(P-1) - 16 ≤ 0 := by
  have hpow : (1-x)^(P-1) ≤ (0.81:ℝ)^6 := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (show 0 < 1-x by linarith only [hx.2]) (by linarith only [hx.1])
      (show (6:ℝ) ≤ P-1 by linarith only [hP.1])
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ (by linarith only [hx.2]) (by linarith only [hx.1]) _)
  have hP2 : P^2-1 ≤ (7.141:ℝ)^2-1 :=
    sub_le_sub (pow_le_pow_left₀ (by linarith only [hP.1]) hP.2 _) le_rfl
  exact sub_nonpos.mpr ((mul_le_mul hP2 hpow
    (Real.rpow_nonneg (by linarith only [hx.2]) _) (by norm_num)).trans (by norm_num))

private lemma long_kernel_concave (hP : P ∈ Icc (7:ℝ) 7.141) :
    ConcaveOn ℝ (Icc (0.19:ℝ) 0.6) (fun x => -kernel P x - 8*x^2) := by
  let f := fun x : ℝ => (1-1/P)*((1-x)^(P+1) - (1-x)) - 8*x^2
  let f' := fun x : ℝ => (1-1/P)*(1-(P+1)*(1-x)^P) - 16*x
  let f'' := fun x : ℝ => (P^2-1)*(1-x)^(P-1) - 16
  have hp : 0 < P := by linarith only [hP.1]
  have h1 (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.6) : HasDerivAt f (f' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := hd.const_sub 1
    convert ((((h.rpow_const (p := P+1) (Or.inl hx0.ne')).sub h).const_mul
      (1-1/P)).sub ((hd.pow 2).const_mul 8)) using 1
    simp only [f', add_sub_cancel_right]
    ring
  have h2 (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.6) : HasDerivAt f' (f'' x) x := by
    have hx0 : 0 < 1-x := by linarith only [hx.2]
    have hd := hasDerivAt_id' x
    have h := (hd.const_sub 1).rpow_const (p := P) (Or.inl hx0.ne')
    convert ((((h.const_mul (P+1)).const_sub 1).const_mul (1-1/P)).sub
      (hd.const_mul 16)) using 1
    unfold f''
    field_simp
    ring
  have hc : ConcaveOn ℝ (Icc (0.19:ℝ) 0.6) f :=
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
    ConcaveOn ℝ (Icc (0.19:ℝ) 0.6) (fun x => affineGap a x - 8*x^2) := by
  let g := fun t : ℝ => a*(t-0.2845)-E a
  have hd (t : ℝ) : HasDerivAt g a t := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).sub_const 0.2845).const_mul a).sub_const (E a))
  have he {x : ℝ} (hx : x ∈ Icc (0.19:ℝ) 0.6) :
      -Real.log x + -(1/6) + (1/6)/x = longTime x := by
    have hx0 : 0 < x := by linarith only [hx.1]
    unfold longTime
    field_simp
    ring
  have ht (x : ℝ) (hx : x ∈ Icc (0.19:ℝ) 0.6) :
      0 < x ∧ (1/6) ≤ x ∧ 0 ≤ -Real.log x + -(1/6) + (1/6)/x := by
    rw [he hx]
    exact ⟨by linarith only [hx.1], by linarith only [hx.1],
      add_nonneg (neg_nonneg.mpr
        (Real.log_nonpos (by linarith only [hx.1]) (by linarith only [hx.2])))
        (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hx.2]))
          (by linarith only [hx.1]))⟩
  have hc := growth_perspective_concave (D := fun _ => a) (convex_Icc _ _)
    (by norm_num) ht hd (fun _ _ => ha) (fun _ _ _ h => by linarith only [h])
  apply (hc.add (long_kernel_concave (P := 7.141) (by norm_num))).congr
  intro x hx
  rw [Pi.add_apply, he hx]
  unfold affineGap g
  ring

/-- The explicit uniform reserve in seven-normal.md (5), proved for
the affine lower envelope and hence also for the optimal price. -/
theorem long_middle_margin (hv : v ∈ Icc (0.19:ℝ) 0.6) :
    ∃ a ∈ Icc (0:ℝ) 0.774, 1/4000 < affineGap a v := by
  obtain ⟨a,l,r,ha,hl,hr,hv',h₁,h₂⟩ := LongCert.cover hv
  have hc : ConcaveOn ℝ (Icc (0.19:ℝ) 0.6) (fun u => 8*(l+r)*u) :=
    (concaveOn_id (convex_Icc _ _)).smul (c := 8*(l+r)) (by linarith only [hl.1, hr.1])
  have h := ((gap_concave ha.1).add hc).min_le_of_mem_Icc hl hr hv'
  simp only [Pi.add_apply] at h
  have hm : 1/4000+2*(r-l)^2+8*l*r < affineGap a v-8*v^2+8*(l+r)*v :=
    lt_of_lt_of_le (lt_min (by linarith only [h₁]) (by linarith only [h₂])) h
  exact ⟨a, ha, by linarith only [hm, sq_nonneg (2*v-l-r)]⟩

/-- The affine lower bound is strict, including at the endpoints of
the checked pieces. -/
theorem long_middle (hv : v ∈ Icc (0.19:ℝ) 0.6) :
    ∃ a ∈ Icc (0:ℝ) 0.774,
      heightFactor 7.141 v < longTime v + (a*(longTime v-0.2845)-E a) := by
  obtain ⟨a, ha, hm⟩ := long_middle_margin hv
  have hgap : 0 < affineGap a v := by linarith only [hm]
  have hv0 : 0 < v := by linarith only [hv.1]
  have he : v * heightFactor 7.141 v = kernel 7.141 v := by
    unfold heightFactor kernel
    field_simp
  refine ⟨a, ha, lt_of_mul_lt_mul_left ?_ hv0.le⟩
  rw [he]
  exact sub_pos.mp hgap

/-- The half-width cutoff of the higher-dimensional branches is not
valid here. Interpolate entropy from 3/5 instead. -/
private theorem beyond_three_fifths (hv : v ∈ Ico (0.6:ℝ) 1) :
    heightFactor 7.141 v < longTime v := by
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
  have hγ : (1:ℝ)-1/7.141 < 3/4 + (1/6) := by norm_num
  have h₁ := sub_pos.mpr hv.2
  unfold heightFactor longTime
  refine (mul_le_of_le_one_right (div_nonneg (mul_nonneg (by norm_num) h₁.le) hv0.le)
    (sub_le_self _ (Real.rpow_nonneg h₁.le 7.141))).trans_lt ?_
  rw [← sub_lt_iff_lt_add, ← sub_div, div_lt_iff₀ hv0]
  linarith only [hh, mul_lt_mul_of_pos_right hγ h₁]

/-- Also applies to preliminary or lower-dimensional prices admitting
these same affine competitors. -/
theorem long_line_of_affine {F : ℝ → ℝ}
    (hb : ∀ a ∈ Icc (0:ℝ) 0.774, ∀ t, a*(t-0.2845)-E a ≤ F t)
    (hp : p ∈ Icc (1:ℝ) 7.141) (hv : v ∈ Ioo (0:ℝ) 1)
    (hc : (1/6)*(1-v)/v ≤ Real.log 2) :
    heightFactor p v < time v + F (time v) := by
  have he : time v = longTime v := by rw [time, min_eq_right hc]; rfl
  rw [he]
  refine (Teichmuller.heightFactor_mono hp.1 hp.2 ⟨hv.1, hv.2.le⟩).trans_lt ?_
  rcases le_total 0.6 v with h | h
  · have h0 : 0 ≤ F (longTime v) := by simpa [E] using hb 0 (by norm_num) (longTime v)
    exact (beyond_three_fifths ⟨h,hv.2⟩).trans_le (le_add_of_nonneg_right h0)
  have hl : 0.19 ≤ v := by
    linarith only [(div_le_iff₀ hv.1).mp hc,
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hv.1.le]
  obtain ⟨a, ha, hm⟩ := long_middle ⟨hl, by linarith only [h]⟩
  exact hm.trans_le (add_le_add le_rfl (hb a ha _))

theorem long_line_strict (hq : admissible q) (ht : T q ∈ Icc (0.2844:ℝ) 0.2845)
    (hp : p ∈ Icc (7.140:ℝ) 7.141) (hv : v ∈ Ioo (0:ℝ) 1)
    (hc : (1/6)*(1-v)/v ≤ Real.log 2) :
    heightFactor p v < time v + B q (time v) := by
  refine long_line_of_affine ?_ ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hv hc
  intro a ha t
  refine le_trans ?_ (B_affine hq ⟨ha.1, ha.2.trans hq.1⟩ t)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2 _) ha.1) le_rfl

theorem long_line (hq : admissible q) (ht : T q ∈ Icc (0.2844:ℝ) 0.2845)
    (hp : p ∈ Icc (7.140:ℝ) 7.141) (hv : v ∈ Ioc (0:ℝ) 1)
    (hc : (1/6)*(1-v)/v ≤ Real.log 2) :
    heightFactor p v ≤ time v + B q (time v) := by
  rcases hv.2.eq_or_lt with h | h
  · subst v
    have hn : 0 ≤ B q 0 := by
      simpa [E] using B_affine hq (a := 0) ⟨le_rfl, by linarith only [hq.1]⟩ 0
    simpa [heightFactor, time, min_eq_right
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))] using hn
  exact (long_line_strict hq ht hp ⟨hv.1,h⟩ hc).le

end JointEntropy.Sept
