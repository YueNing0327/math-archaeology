import JointEntropy.MidTerminal
import JointEntropy.IrregularChord
import JointEntropy.PrefixChoice
import JointEntropy.TentDensity

/-!
# The normal-direction cost of an arbitrary measurable unit line

Use one optimizing prefix for the physical displacement, independently
of the integration variable. Three candidates (empty, this prefix, full)
bound each directional price. Their envelope consists of two tents.
The ratios are filled in at t=0 and t=1 without any division by zero.
-/

noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy

variable {c d p u w t v y z : ℝ} {A : Set ℝ} {r : ℕ}

/-- Conditional occupancies to the right and left of the minimizing cut. -/
private structure CutData (c d t v y z u w : ℝ) : Prop where
  right : u ∈ Icc (0:ℝ) 1
  left : w ∈ Icc (0:ℝ) 1
  ordered : u ≤ w
  occupied : y = (1-t)*u
  gap : z = t*(1-w)
  length : v = (1-t)*u + t*w
  short : c*u ≤ d*(1-u)
  long : d*(1-w) ≤ c*w

/-- Construct a proportion in [0,1], including the null denominator case. -/
private theorem mass_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ q ∈ Icc (0:ℝ) 1, a = b*q ∧ (b=0 → q=0) := by
  rcases (ha.trans hab).eq_or_lt with h | h
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, by rw [mul_zero]; linarith only [ha,hab,h], fun _ => rfl⟩
  exact ⟨a/b, ⟨div_nonneg ha h.le, (div_le_one h).mpr hab⟩, (mul_div_cancel₀ _ h.ne').symm,
    fun hzero => (h.ne' hzero).elim⟩

private theorem cut_data (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (hc : 0 < c) (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1)
    (hy : y = volume.real (A \ Ioo 0 t)) (hz : z = volume.real (Ioo 0 t \ A))
    (hv : v = volume.real A)
    (he : c*y+d*z ≤ c*v) (hf : c*y+d*z ≤ d*(1-v)) :
    ∃ u w, CutData c d t v y z u w := by
  have hfin := measure_ne_top_of_subset hs (measure_Ioo_lt_top (μ := volume)).ne
  have hsub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ht.2
  have hlen : volume.real (Ioo 0 t) = t := by
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left ht.1]
  have hyb : y ≤ 1-t := by
    rw [hy]
    have hsub' : A \ Ioo 0 t ⊆ Ioo 0 1 \ Ioo 0 t := sdiff_subset_sdiff_left hs
    have h := measureReal_mono hsub'
      (measure_ne_top_of_subset sdiff_subset (measure_Ioo_lt_top (μ := volume)).ne)
    rwa [measureReal_sdiff hsub measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo_of_le zero_le_one, hlen, sub_zero] at h
  have hzb : z ≤ t := by rw [hz]; exact (measureReal_mono sdiff_subset measure_Ioo_lt_top.ne).trans_eq hlen
  obtain ⟨u, hu, hyu, htu⟩ := mass_ratio (by rw [hy]; exact measureReal_nonneg) hyb
  obtain ⟨k, hk, hzk, htk⟩ := mass_ratio (by rw [hz]; exact measureReal_nonneg) hzb
  let w := 1-k
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hk.2, sub_le_self _ hk.1⟩
  have hzw : z = t*(1-w) := by simpa [w] using hzk
  have ha := measureReal_inter_add_sdiff (measurableSet_Ioo (a := 0) (b := t)) hfin
  have hb := measureReal_inter_add_sdiff hA (measure_Ioo_lt_top (μ := volume) (a := 0) (b := t)).ne
  rw [inter_comm, ← hz, hlen] at hb
  rw [← hy, ← hv] at ha
  have hv' : v = (1-t)*u+t*w := by linarith only [ha, hb, hyu, hzw]
  have hshort : c*u ≤ d*(1-u) := by
    rcases (sub_nonneg.mpr ht.2).eq_or_lt with h | h
    · rw [htu h.symm, mul_zero, sub_zero, mul_one]; exact hd
    apply (mul_le_mul_iff_right₀ h).mp
    rw [hv', hzw, hyu] at hf
    linarith only [hf]
  have hlong : d*(1-w) ≤ c*w := by
    rcases ht.1.eq_or_lt with h | h
    · rw [show w = 1 by rw [show w = 1-k from rfl, htk h.symm, sub_zero]]
      simp [hc.le]
    apply (mul_le_mul_iff_right₀ h).mp
    rw [hv', hzw, hyu] at he
    linarith only [he]
  refine ⟨u, w, hu, hw, ?_, hyu, hzw, hv', hshort, hlong⟩
  apply (mul_le_mul_iff_right₀ (add_pos_of_pos_of_nonneg hc hd)).mp
  linarith only [hshort, hlong]

private theorem three_tents {s P : ℝ} (h : CutData c d t v y z u w)
    (he : P ≤ (1-s)*v) (hf : P ≤ s*(1-v)) (hm : P ≤ (1-s)*y+s*z) :
    P ≤ (1-t)*tent s u + t*tent s w := by
  unfold tent
  rcases le_total s u with hsu | hsu
  · rw [min_eq_left hsu, min_eq_left (hsu.trans h.ordered)]
    rw [h.length] at hf
    linarith only [hf]
  rw [min_eq_right hsu]
  rcases le_total s w with hsw | hsw
  · rw [min_eq_left hsw]
    rw [h.occupied, h.gap] at hm
    linarith only [hm]
  · rw [min_eq_right hsw]
    rw [h.length] at he
    linarith only [he]

/-- The terminal bound is valid even at zero mass. The minimum in
terminalTime permits either of the two tested endpoints. -/
private theorem mid_endpoint {δ : ℝ} (hr : 9 ≤ r)
    (hp : p ∈ Ioc (1:ℝ) (R (r+2))) (hv : v ∈ Icc (0:ℝ) 1)
    (hδ : δ = Real.log 2*v ∨ δ = 0.173*(1-v)) :
    kernel p v ≤ irregularLine (midB r) v δ := by
  rcases hv.1.eq_or_lt with hv0 | hv0
  · simp [← hv0, kernel, irregularLine]
  have h := mid_terminal hr hp (v := v) ⟨hv0, hv.2⟩
  have htime : terminalTime v ≤ -Real.log v + δ/v := by
    unfold terminalTime
    apply add_le_add_right
    rcases hδ with rfl | rfl
    · rw [mul_div_cancel_right₀ _ hv0.ne']
      exact min_le_left _ _
    · exact min_le_right _ _
  have he : v * heightFactor p v = kernel p v := by
    unfold heightFactor kernel
    field_simp
  have hlog : -Real.log (v * Real.exp (-δ/v)) = -Real.log v + δ/v := by
    rw [Real.log_mul hv0.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
    ring
  unfold irregularLine
  rw [← he, hlog]
  exact mul_le_mul_of_nonneg_left
    (h.trans (add_le_add htime (midB_mono (by exact_mod_cast hr) htime))) hv0.le

private theorem empty_test (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ) :
    minFee A c d ≤ c * volume.real A := by
  simpa using minFee_le hA hs c d (left_mem_Icc.mpr zero_le_one)

private theorem full_test (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ) :
    minFee A c d ≤ d * (1-volume.real A) := by
  have h := minFee_le hA hs c d (right_mem_Icc.mpr zero_le_one)
  rw [sdiff_eq_empty.mpr hs, measureReal_sdiff hs hA measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo_of_le zero_le_one] at h
  simpa using h

theorem minFee_density_integrable (hp : 1 < p) (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    IntegrableOn (fun s => minFee A (1-s) s * tentDensity p s) (Ioo (0:ℝ) 1) volume := by
  have h : Continuous (fun s => minFee A (1-s) s) :=
    (minFee_continuous hA hs).comp ((continuous_const.sub continuous_id').prodMk continuous_id')
  exact (h.mul (tentDensity_continuous hp)).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private theorem integrated_tents (hp : 1 < p) (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (ht : t ∈ Icc (0:ℝ) 1)
    (h : CutData c d t (volume.real A) (volume.real (A \ Ioo 0 t))
      (volume.real (Ioo 0 t \ A)) u w) :
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      (1-t)*kernel p u + t*kernel p w := by
  have hu := tent_density_integrable hp u
  have hw := tent_density_integrable hp w
  unfold IntegrableOn at hu hw
  rw [← tent_density hp h.right, ← tent_density hp h.left, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hu.const_mul _) (hw.const_mul _)]
  refine integral_mono_ae (minFee_density_integrable hp hA hs)
    ((hu.const_mul _).add (hw.const_mul _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  have hpt := three_tents h (empty_test hA hs (1-s) s) (full_test hA hs (1-s) s)
    (minFee_le hA hs (1-s) s ht)
  exact (mul_le_mul_of_nonneg_right hpt
    (tentDensity_nonneg hp (Ioo_subset_Icc_self hs'))).trans_eq (by ring)

/-- The three-prefix envelope before specializing to the middle range. -/
theorem minFee_chord (hp : 1 < p) (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (hc : 0 < c) (hd : 0 ≤ d) :
    ∃ t u w : ℝ, t ∈ Icc (0:ℝ) 1 ∧ u ∈ Icc (0:ℝ) 1 ∧ w ∈ Icc (0:ℝ) 1 ∧ u ≤ w ∧
      c*u ≤ d*(1-u) ∧ d*(1-w) ≤ c*w ∧
      volume.real A = (1-t)*u+t*w ∧ minFee A c d = (1-t)*(c*u)+t*(d*(1-w)) ∧
      (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
        (1-t)*kernel p u + t*kernel p w := by
  obtain ⟨t, ht, heq⟩ := minFee_attained hA hs c d
  obtain ⟨u, w, h⟩ := cut_data hA hs hc hd ht rfl rfl rfl
    (heq.ge.trans (empty_test hA hs c d)) (heq.ge.trans (full_test hA hs c d))
  exact ⟨t, u, w, ht, h.right, h.left, h.ordered, h.short, h.long, h.length,
    by rw [heq, h.occupied, h.gap]; ring, integrated_tents hp hA hs ht h⟩

/-- Analytic transfer from terminal lines to all measurable lines. -/
theorem irregular_of_terminal {B : ℝ → ℝ} {K : ℝ}
    (hp : 1 < p) (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (hc : 0 < c) (hd : 0 ≤ d) (hcd : c+d ≤ 1)
    (hm : Monotone B) (hB : ConcaveOn ℝ univ (fun z => B z - K*z^2/2))
    (hK : K ∈ Icc (0:ℝ) (1/4))
    (hend : ∀ v ∈ Icc (0:ℝ) 1, ∀ δ, δ = c*v ∨ δ = d*(1-v) →
      kernel p v ≤ irregularLine B v δ) :
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      irregularLine B (volume.real A) (minFee A c d) := by
  obtain ⟨t,u,w,ht,hu,hw,huw,h₁,h₂,hv,hδ,hP⟩ := minFee_chord hp hA hs hc hd
  rw [hv,hδ]
  exact irregular_line hm hB hK hcd hu.1 huw h₁ h₂ ht hP (hend u hu _ (.inl rfl))
    (hend w hw _ (.inr rfl))

/-- actual §3 with the physical middle-dimensional price, at the exact
rectangle exponent, including null lines. -/
theorem mid_irregular (hr : 9 ≤ r) (hp : p ∈ Ioc (1:ℝ) (R (r+2)))
    (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    let v := volume.real A
    let ξ := -Real.log v + 2*Real.log 2*height 0.173 A/v
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤ v*(ξ + midB r ξ) := by
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  have h := irregular_of_terminal hp.1 hA hs (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (by norm_num : (0:ℝ) ≤ 0.173) (by linarith only [Real.log_two_lt_d9])
    (midB_mono hr') (midB_semiconcave hr') (by norm_num)
    (fun _ hv _ hδ => mid_endpoint hr hp hv hδ)
  rw [minFee_eq_height hs] at h
  refine h.trans_eq ?_
  dsimp only [irregularLine]
  by_cases hv : volume.real A = 0
  · simp [hv]
  rw [Real.log_mul hv (Real.exp_pos _).ne', Real.log_exp, neg_div,
    show ∀ x y : ℝ, -(x + -y) = -x+y by intros; ring]

end JointEntropy
