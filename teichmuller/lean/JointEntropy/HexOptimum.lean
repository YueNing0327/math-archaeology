import JointEntropy.GridShares

/-! Six-height §2 and six-height-dual §2. Use a two-point convexity
inequality in the positive denominator, rather than differentiating
the maximum. At the unrestricted optimizer one coefficient is one;
below that optimizer it is at most one. -/
open Set
namespace JointEntropy.Hex

variable {p r y Q : ℝ}

private theorem discount_convex (hp : 1 < p) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ => x^(-Grid.gamma p)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Ioi (0:ℝ) (𝕜 := ℝ)) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (Real.log x * -Grid.gamma p))
    (mem_univ (Real.log y * -Grid.gamma p)) ha hb hab
  simp only [smul_eq_mul] at hxy hlog hexp ⊢
  rw [Real.rpow_def_of_pos (mem_Ioi.mp hxy), Real.rpow_def_of_pos (mem_Ioi.mp hx),
    Real.rpow_def_of_pos (mem_Ioi.mp hy)]
  refine le_trans (Real.exp_le_exp.mpr ?_) hexp
  linarith only [mul_le_mul_of_nonpos_right hlog (neg_nonpos.mpr (Grid.gamma_pos hp).le)]

private theorem chord {b c u w : ℝ} (hp : 1 < p) (hy : 0 ≤ y)
    (hu : 0 < u) (hc : 0 < c) (hw : w ∈ Icc (0:ℝ) 1)
    (he : (1-w)*u + w*(c*(1+y)) = 1+y*b) :
    Grid.disc p (y*b) ≤ (1-w)*u^(-Grid.gamma p) + (w/c^Grid.gamma p)*Grid.disc p y := by
  have h := (discount_convex hp).2 (mem_Ioi.mpr hu)
    (mem_Ioi.mpr (by positivity : 0 < c*(1+y))) (sub_nonneg.mpr hw.2) hw.1 (by ring)
  simp only [smul_eq_mul, he] at h
  rw [Real.mul_rpow hc.le (by positivity : 0 ≤ 1+y), Real.rpow_neg hc.le,
    ← mul_assoc w, ← div_eq_mul_inv] at h
  exact h

private theorem critical_power (hp : 1 < p) (hr : r ∈ Ioo (0:ℝ) 1) :
    (r^(p/(1+Grid.gamma p)))^(1+Grid.gamma p) = r^p := by
  have hg := Grid.gamma_pos hp
  rw [← Real.rpow_mul hr.1.le, div_mul_cancel₀ _ (by positivity)]

/-- The all-scale height loss of six-height (4), before multiplication by r. -/
theorem all_power (hp : 1 < p) (hr : r ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) :
    Grid.disc p (y*r^p) - Grid.disc p y ≤
      (1-r^((p-1)/(1+Grid.gamma p))) *
        ((1-r^((p-1)/(1+Grid.gamma p)))/(1-r^p))^Grid.gamma p := by
  let a := r^(p/(1+Grid.gamma p))
  let w := r^((p-1)/(1+Grid.gamma p))
  have hp0 := zero_lt_one.trans hp
  have hg := Grid.gamma_pos hp
  have ha : 0 < a := Real.rpow_pos_of_pos hr.1 _
  have hw : 0 < w := Real.rpow_pos_of_pos hr.1 _
  have hw1 : w < 1 :=
    Real.rpow_lt_one hr.1.le hr.2 (div_pos (sub_pos.mpr hp) (by positivity))
  have hb : r^p < 1 := Real.rpow_lt_one hr.1.le hr.2 hp0
  have hwg : w = a^Grid.gamma p := by
    unfold w a
    rw [← Real.rpow_mul hr.1.le]
    congr 1
    rw [div_mul_eq_mul_div, show p*Grid.gamma p = p-1 by
      rw [Grid.gamma, mul_sub, mul_one, mul_one_div_cancel hp0.ne']]
  have hab : w*a = r^p := by
    rw [hwg, ← Real.rpow_add_one ha.ne', add_comm (Grid.gamma p), critical_power hp hr]
  have hu := div_pos (sub_pos.mpr hb) (sub_pos.mpr hw1)
  have he : (1-w)*((1-r^p)/(1-w)) + w*(a*(1+y)) = 1+y*r^p := by
    rw [mul_div_cancel₀ _ (sub_pos.mpr hw1).ne', ← mul_assoc, hab]
    ring
  have h := chord hp hy hu ha ⟨hw.le,hw1.le⟩ he
  rw [← hwg, div_self hw.ne', one_mul, Real.rpow_neg hu.le,
    ← Real.inv_rpow hu.le, inv_div] at h
  exact sub_le_iff_le_add.mpr h

/-- For a cutoff Q preceding the critical point the exact loss is
attained at Q, including equality at the critical point. -/
theorem limited_power (hp : 1 < p) (hr : r ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y)
    (hQ : y ≤ Q) (ha : (1+Q)*r^(p/(1+Grid.gamma p)) ≤ 1+Q*r^p) :
    Grid.disc p (y*r^p) - Grid.disc p y ≤ Grid.disc p (Q*r^p) - Grid.disc p Q := by
  let c := (1+Q*r^p)/(1+Q)
  let w := r^p/c
  have hg := Grid.gamma_pos hp
  have hQ0 := hy.trans hQ
  have hb : 0 < r^p := Real.rpow_pos_of_pos hr.1 _
  have hb' := Real.rpow_lt_one hr.1.le hr.2 (zero_lt_one.trans hp)
  have hu : 0 < 1+Q*r^p := by positivity
  have hD : 0 < 1+Q := by positivity
  have hc : 0 < c := div_pos hu hD
  have hca : r^(p/(1+Grid.gamma p)) ≤ c :=
    (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact ha)
  have hw : w ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hb.le hc.le, (div_le_one hc).mpr ((le_div_iff₀ hD).mpr ?_)⟩
    linarith only [hb']
  have ht : w/c^Grid.gamma p ≤ 1 := by
    rw [div_le_one (by positivity), show w = r^p/c from rfl, div_le_iff₀ hc,
      ← Real.rpow_add_one hc.ne', add_comm (Grid.gamma p)]
    exact (critical_power hp hr).symm.trans_le
      (Real.rpow_le_rpow (Real.rpow_pos_of_pos hr.1 _).le hca (by positivity))
  have hcQ : c*(1+Q) = 1+Q*r^p := div_mul_cancel₀ _ hD.ne'
  have he : (1-w)*(1+Q*r^p) + w*(c*(1+y)) = 1+y*r^p := by
    conv => lhs; rw [← hcQ]
    rw [sub_mul, one_mul, ← mul_assoc w c, ← mul_assoc w c,
      show w*c = r^p from div_mul_cancel₀ _ hc.ne', hcQ]
    ring
  have hs : Grid.disc p (Q*r^p) = (c^Grid.gamma p)⁻¹ * Grid.disc p Q := by
    rw [Grid.disc, Grid.disc, ← hcQ, Real.mul_rpow hc.le hD.le, Real.rpow_neg hc.le]
  have hd : 0 ≤ Grid.disc p y - Grid.disc p Q :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right hQ _) (neg_nonpos.mpr hg.le))
  have h := chord hp hy hu hc hw he
  change Grid.disc p (y*r^p) ≤
    (1-w)*Grid.disc p (Q*r^p) + (w/c^Grid.gamma p)*Grid.disc p y at h
  rw [hs, div_eq_mul_inv] at h
  rw [hs]
  rw [div_eq_mul_inv] at ht
  linarith only [h, mul_le_of_le_one_left hd ht]

end JointEntropy.Hex
