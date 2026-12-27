import JointEntropy.OctTag
import JointEntropy.OctBridge
import JointEntropy.OctOverlap
import JointEntropy.Demand
import JointEntropy.LowArea
import JointEntropy.BudgetRows

/-! Eight-dimensional high sheets, including the empty bad class.
The projection uses the same original sheet and takes the limit in
the four physical coefficients, not in the integrands. -/
open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Oct

section Rows

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v l : Y → ℝ} {b p z : ℝ}

/-- No good-row credit is needed in the high regime. -/
private theorem large_rows
    (hm : Measurable v) (hv : Integrable v ν) (hl : Integrable l ν)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (hi : Integrable (fun y => rowTerm 1.613 (H₁ p z) (S p z) (l y) (v y)) ν)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : ν.real {y | 0 < v y} = b)
    (hp : 1 < p) (hz : 0 < z) (hc : Large p z b) :
    let L := 1-9/8*1.613*H₁ p z
    let J := min (L*cap rho b) (A₀*(L-0.89*H₂ p z))
    0 ≤ D p z*b^2 + (∫ y, rowTerm 1.613 (H₁ p z) (S p z) (l y) (v y) ∂ν) +
      J*(∫ y, v y ∂ν) := by
  intro L J
  obtain ⟨hh, hh₂, hD⟩ := physical_signs hp hz
  obtain ⟨ha, hN, hsheet, hend⟩ := hc
  obtain ⟨hs, hd₁⟩ := max_le_iff.mp hsheet
  let a := 1-1.613*H₁ p z
  have hd : demand 1.613 a (D p z*b) ≤ S p z + J := by
    -- The second branch is largest at the zero-width endpoint.
    have hmono := demand_mono_q (by norm_num : (1:ℝ) ≤ 1.613)
      ha (le_refl 0) (mul_nonneg hD hb.1.le)
    unfold J
    rw [add_min]
    exact le_min (sub_le_iff_le_add.mp hd₁) (hmono.trans (sub_le_iff_le_add.mp hend))
  have hcap : 0 ≤ cap rho b := by
    have hr : 0 < rho := one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    exact le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (JointEntropy.price_nonneg (Ioc_subset_Icc_self hb))
  have hL : 0 ≤ L := hN.le.trans (sub_le_self _ (mul_nonneg (by norm_num) hh₂))
  have hA : 0 ≤ A₀ := mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
  have hJ : 0 ≤ J := le_min (mul_nonneg hL hcap) (mul_nonneg hA hN.le)
  have hhlog : 0*(1-b) ≤ a*Real.log (1+D p z*b/a) := by
    rw [zero_mul]
    exact mul_nonneg ha.le (Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hD hb.1.le) ha.le)))
  have ht := budget_rows hm hv hl hvl hi hb he (by norm_num) hh ha rfl hD le_rfl
    (mul_nonneg (by norm_num) ha.le) (add_nonneg hs hJ) hhlog
    (by simpa [refund] using hd)
  have hr : (∫ y in {y | 0 < v y}, v y ∂ν) = ∫ y, v y ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      le_antisymm (not_lt.mp hy) (hvl y).1
  simpa [hr, goodCredit] using ht

/-- Empty bad class: the totalized layer kernel really is zero and no
logarithmic comparison at b = 0 is made. -/
private theorem empty_rows {F h s : ℝ} (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (he : ν.real {y | 0 < v y} = 0) (hF : 1 ≤ F) (ha : 0 < 1-F*h) :
    rawT2 0 p ν v = 0 ∧ 0 ≤ ∫ y, rowTerm F h s (l y) (v y) ∂ν := by
  have hzero : ν {y | 0 < v y} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  constructor
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hm : ν {y | t < v y} = 0 :=
      measure_mono_null (fun _ hy => (mem_Ioi.mp ht).trans hy) hzero
    have hl : level ν v t = 0 := by simp [level, measureReal_def, hm]
    rw [hl, zero_mul]
  · apply integral_nonneg_of_ae
    have hnull : ∀ᵐ y ∂ν, ¬ 0 < v y := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hnull] with y hy
    have hzy : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
    rw [hzy]
    have hly : 0 ≤ l y := by linarith only [(hvl y).1, (hvl y).2]
    simpa using good_row (s := s) (b := 0) (e := 0) hF ha rfl (by simp) le_rfl hly

end Rows

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R M p q b z : ℝ}

/-- The checked budget implies the actual high-sheet inequality. -/
theorem large_plane (hbgt : Budget p)
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : admissible q) (hp : p ∈ Icc (6.696:ℝ) 6.697) (hz : 2.5 ≤ z)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    0 ≤ Low.planeBalance (tariff hq) p b (H₁ p z) (H₂ p z) (D p z) (S p z) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hp' : 1 < p := by linarith only [hp.1]
  have hz0 : 0 < z := by linarith only [hz]
  have hw (b' : ℝ) (hb : b' ∈ Ioc (0:ℝ) 1) : Large p z b' := (hbgt z hz0 b' hb).2 hz
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hF : (1:ℝ) ≤ 1.613 := by norm_num
  obtain ⟨hh, hh₂, _⟩ := physical_signs hp' hz0
  obtain ⟨hm, hv, hl, hvl, hi⟩ := row_data (δ := volume.restrict U)
    hR hs hI hF (H₁ p z) (S p z)
  refine le_trans ?_ (Low.budget_expand hU hlen hS hUs hR hs hI (tariff hq) hh)
  rcases hb.1.eq_or_lt with hzero | hpos
  · subst hzero
    obtain ⟨ha, hn, _⟩ := hw 1 (by norm_num)
    obtain ⟨ht, hrow⟩ := empty_rows (p := p) (s := S p z) hvl he hF ha
    have hH : 0 ≤ correctedEntropy U I :=
      le_trans (integral_nonneg fun x => H_nonneg (occ_mem_all (fun _ _ => rowIndicator_mem _ _) x))
        (entropy_le_corrected hU hS hUs hR hs hI)
    have hL : 0 ≤ 1-9/8*1.613*H₁ p z :=
      hn.le.trans (sub_le_self _ (mul_nonneg (by norm_num) hh₂))
    dsimp only [tariff]
    rw [ht]
    linarith only [hrow, mul_nonneg hL hH]
  · have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hpos, hb.2⟩
    have hc := hw b hb'
    have hrow := large_rows hm hv hl hvl hi hb' he hp' hz0 hc
    have ho := mid_overlap hU hS hUs hR hs hI hp hb' he hh₂ hc.2.1
    exact hrow.trans (add_le_add_right ho _)

open Tall in
private theorem coefficients_limit {p : ℝ} (hp : 1 < p) :
    Tendsto (h p) atTop (𝓝 0) ∧ Tendsto (h₂ p) atTop (𝓝 0) ∧
    Tendsto (Tall.D p) atTop (𝓝 1) ∧ Tendsto (s p) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp
  have hg : 0 < gamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hpow (c : ℝ) : Tendsto (fun z : ℝ => (c/z)^p) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp0.ne'] using!
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).rpow_const (p := p) (Or.inr hp0.le)
  have ht : Tendsto (tau p) atTop (𝓝 0) := hpow 1
  have hx : Tendsto (x p) atTop (𝓝 0) := hpow _
  have hw {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun z => (1+f z)^gamma p) atTop (𝓝 1) := by
    simpa only [add_zero, Real.one_rpow] using!
      (hf.const_add 1).rpow_const (p := gamma p) (Or.inr hg.le)
  have hX : Tendsto (X p) atTop (𝓝 1) := hw ht
  have hY : Tendsto (Y p) atTop (𝓝 1) := by
    simpa only [div_one] using! hX.div (hw hx) one_ne_zero
  have hx' : Tendsto (x p) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact Real.rpow_pos_of_pos (by positivity : 0 < 0.695*11.63/z) _
  have hR : Tendsto (Tall.R p) atTop (𝓝 0) := by
    unfold Tall.R
    simp_rw [one_div]
    exact (tendsto_rpow_neg_atTop hg).comp (tendsto_atTop_add_const_left _ _
      hx'.inv_tendsto_nhdsGT_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero, zero_div] using!
      ((hX.div_atTop tendsto_id).sub ht).div_const (gamma p)
  · exact (((tendsto_const_nhds.sub hR).const_mul (0.55*11.63)).mul hX).div_atTop
      (tendsto_id.const_mul_atTop hg)
  · have hc := (hX.const_mul 0.45).add (hY.const_mul 0.55)
    rw [show (0.45:ℝ)*1+0.55*1 = 1 by norm_num] at hc
    exact hc
  · simpa only [mul_zero, zero_mul, zero_div, sub_zero] using!
      ((((hx.const_mul 0.55).mul hY).div_const 0.695).sub ht)

/-- Fix p at the lower endpoint; the area price does not depend on p. -/
theorem projection (hbgt : Budget 6.696)
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hq : admissible q) :
    let b := (volume.restrict U).real {y | 0 < height (1/6) (I y)}
    Low.areaPrice (tariff hq) U I ≤ 1+b^2 := by
  intro b
  let V := ∫ y in U, height (1/6) (I y)
  let T := rawT2 b 6.696 (volume.restrict U) (fun y => height (1/6) (I y))
  let C := 1-Low.areaPrice (tariff hq) U (firstRows I)
  obtain ⟨hh,hh₂,hD,hs'⟩ := coefficients_limit (p := 6.696) (by norm_num)
  have ht := ((((tendsto_const_nhds (x := 1-Low.areaPrice (tariff hq) U I)).sub
    (hh.mul_const C)).add (hD.mul_const (b^2))).sub (hh₂.mul_const T)).add (hs'.mul_const V)
  have he : 0 ≤ 1-Low.areaPrice (tariff hq) U I-0*C+1*b^2-0*T+0*V := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (2.5:ℝ)] with z hz
    obtain ⟨he₁, he₂, heD, heS⟩ := coefficients_eq (by norm_num : (1:ℝ) < 6.696)
      (show 0 < z by linarith only [hz])
    have hh' := large_plane (p := 6.696) hbgt hU hlen hS hUs hR hs hI hq (by norm_num) hz rfl
    rw [he₁, he₂, heD, heS] at hh'
    exact hh'
  linarith only [he]

end JointEntropy.Oct
