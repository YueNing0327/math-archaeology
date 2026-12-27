import JointEntropy.SeptCells

/-! Soundness of the seven-dimensional linear test, for every positive
width up to one. Two endpoints handle the affine overlap price. A single
log tangent, at the stationary point capped at one, handles the other
branch without evaluating log at zero. -/

namespace JointEntropy.Sept.Check
open JointEntropy.Cert

private theorem linear_peak {a k d b : ℝ} (ha : 0 < a) (hk : 0 < k) (hd : 0 < d)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    let y := min 1 (2*a/(k*d))
    2*a*(Real.log b - Real.log y) ≤ k*d*(b-y) := by
  intro y
  have hkd := mul_pos hk hd
  have hy : 0 < y := lt_min zero_lt_one (by positivity)
  have ht := Real.log_le_sub_one_of_pos (div_pos hb.1 hy)
  rw [Real.log_div hb.1.ne' hy.ne'] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*a)).trans ?_
  unfold y
  rcases le_total 1 (2*a/(k*d)) with h | h
  · rw [min_eq_left h, div_one]
    exact mul_le_mul_of_nonpos_right (by simpa only [one_mul] using (le_div_iff₀ hkd).mp h)
      (sub_nonpos.mpr hb.2)
  rw [min_eq_right h]
  exact le_of_eq (by field_simp)

private theorem linear_bound {w k a d t b : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hd : 0 < d) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hl : w-k*a-a*A₀ ≤ t) (hr : w-k*(a+d) ≤ t)
    (hp : let y := min 1 (2*a/(k*d)); w-k*(a+d*y)+2*a*Real.log y ≤ t) :
    w-k*(a+d*b)-a*cap (1/A₀) b ≤ t := by
  rw [cap, one_div, one_div, inv_inv, JointEntropy.price]
  rcases le_total (A₀*(1-b)) (-2*Real.log b) with h | h
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb.2),
      mul_le_mul_of_nonneg_left hr hb.1.le]
  rw [min_eq_right h]
  linarith only [hp, linear_peak ha hk hd hb]

theorem linear_sound {W K A D T : Cert.I} {w k a d t b : ℝ} {h : List Cert.I}
    (hw : W.Holds w) (hk : K.Holds k) (ha : A.Holds a) (hd : D.Holds d)
    (ht : T.Holds t) (hb : b ∈ Set.Ioc (0:ℝ) 1) (hc : linear W K A D T h = true) :
    0 < a ∧ 0 < k ∧ 0 < d ∧ w-k*(a+d*b)-a*cap (1/A₀) b ≤ t := by
  simp only [linear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ha₀,hk₀⟩,hd₀⟩,hl⟩,hr⟩,hp⟩ := hc
  have h1 : (Cert.q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have h2 : (Cert.q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have h12 : (Cert.q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
  have hy := h1.cap ((h2.mul ha).div (hk.mul hd))
  have hfee := ha.mul (h12.mul Nine.Check.logTwo_holds)
  refine ⟨ha.pos ha₀, hk.pos hk₀, hd.pos hd₀, linear_bound (ha.pos ha₀)
    (hk.pos hk₀) (hd.pos hd₀) hb ?_ ?_ ?_⟩
  · exact ((hw.sub (hk.mul ha)).sub hfee).le ht hl
  · exact (hw.sub (hk.mul (ha.add hd))).le ht hr
  · exact ((hw.sub (hk.mul (ha.add (hd.mul hy)))).add
      ((h2.mul ha).mul (hy.log (hint h 0)))).le ht hp

end JointEntropy.Sept.Check
