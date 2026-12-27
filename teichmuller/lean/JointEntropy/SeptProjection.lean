import JointEntropy.SeptDefs

open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Sept
variable {U : Set ℝ} {I : ℝ → Set ℝ} {R M q : ℝ}

private theorem coefficients_limit {p : ℝ} (hp : 1 < p) :
    Tendsto (tailH p) atTop (𝓝 0) ∧ Tendsto (tailH₂ p) atTop (𝓝 0) ∧
    Tendsto (tailD p) atTop (𝓝 1) ∧ Tendsto (tailS p) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp
  have hg : 0 < tailGamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hpow (c : ℝ) : Tendsto (fun z : ℝ => (c/z)^p) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp0.ne'] using!
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).rpow_const (p := p) (Or.inr hp0.le)
  have ht : Tendsto (tailTau p) atTop (𝓝 0) := hpow 1
  have hx : Tendsto (tailXsmall p) atTop (𝓝 0) := hpow _
  have hw {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun z => (1+f z)^tailGamma p) atTop (𝓝 1) := by
    simpa only [add_zero, Real.one_rpow] using!
      (hf.const_add 1).rpow_const (p := tailGamma p) (Or.inr hg.le)
  have hX : Tendsto (tailX p) atTop (𝓝 1) := hw ht
  have hY : Tendsto (tailY p) atTop (𝓝 1) := by
    simpa only [div_one] using! hX.div (hw hx) one_ne_zero
  have hx' : Tendsto (tailXsmall p) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact Real.rpow_pos_of_pos (by positivity : 0 < 0.55*11.14/z) _
  have hR : Tendsto (tailR p) atTop (𝓝 0) := by
    unfold tailR
    simp_rw [one_div]
    exact (tendsto_rpow_neg_atTop hg).comp (tendsto_atTop_add_const_left _ _
      hx'.inv_tendsto_nhdsGT_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero, zero_div] using!
      ((hX.div_atTop tendsto_id).sub ht).div_const (tailGamma p)
  · exact (((tendsto_const_nhds.sub hR).const_mul (0.70*11.14)).mul hX).div_atTop
      (tendsto_id.const_mul_atTop hg)
  · have hc := (hX.const_mul 0.30).add (hY.const_mul 0.70)
    rw [show (0.30:ℝ)*1+0.70*1 = 1 by norm_num] at hc
    exact hc
  · simpa only [mul_zero, zero_mul, zero_div, sub_zero] using!
      ((((hx.const_mul 0.70).mul hY).div_const 0.55).sub ht)

/-- Fix p at the lower endpoint; the area price does not depend on p. -/
theorem projection
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hq : admissible q) :
    let b := (volume.restrict U).real {y | 0 < height (1/6) (I y)}
    Low.areaPrice (tariff hq) U I ≤ 1+b^2 := by
  intro b
  let V := ∫ y in U, height (1/6) (I y)
  let T := rawT2 b 7.140 (volume.restrict U) (fun y => height (1/6) (I y))
  let C := 1-Low.areaPrice (tariff hq) U (firstRows I)
  obtain ⟨hh,hh₂,hD,hs'⟩ := coefficients_limit (p := 7.140) (by norm_num)
  have ht := ((((tendsto_const_nhds (x := 1-Low.areaPrice (tariff hq) U I)).sub
    (hh.mul_const C)).add (hD.mul_const (b^2))).sub (hh₂.mul_const T)).add (hs'.mul_const V)
  have he : 0 ≤ 1-Low.areaPrice (tariff hq) U I-0*C+1*b^2-0*T+0*V := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (20:ℝ)] with z hz
    exact seven_tail (p := 7.140) (t₀ := Sept.T q) hU hlen hS hUs hR hs hI hq
      (by linarith only [(T_bounds hq).1]) (by norm_num) hz rfl
  linarith only [he]

end JointEntropy.Sept


