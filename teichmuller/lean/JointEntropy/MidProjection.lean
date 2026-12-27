import JointEntropy.MidPlane

/-! Take the tall-plane limit on one fixed sheet. The prices do not
depend on z. The projection bill therefore uses the same lengths and
the original bad mass that occur in the two-layer estimate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy
open MidTall

theorem mid_coefficients_limit {p : ℝ} (hp : 1 < p) :
    Tendsto (h p) atTop (𝓝 0) ∧ Tendsto (h₂ p) atTop (𝓝 0) ∧
    Tendsto (D p) atTop (𝓝 1) ∧ Tendsto (s p) atTop (𝓝 0) := by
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
    exact Real.rpow_pos_of_pos (by positivity : 0 < 0.818*11.48/z) _
  have hR : Tendsto (R p) atTop (𝓝 0) := by
    unfold R
    simp_rw [one_div]
    exact (tendsto_rpow_neg_atTop hg).comp (tendsto_atTop_add_const_left _ _
      hx'.inv_tendsto_nhdsGT_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero, zero_div] using!
      ((hX.div_atTop tendsto_id).sub ht).div_const (gamma p)
  · exact (((tendsto_const_nhds.sub hR).const_mul (0.52*11.48)).mul hX).div_atTop
      (tendsto_id.const_mul_atTop hg)
  · have hc := (hX.const_mul 0.48).add (hY.const_mul 0.52)
    rw [show (0.48:ℝ)*1+0.52*1 = 1 by norm_num] at hc
    exact hc
  · simpa only [mul_zero, zero_mul, zero_div, sub_zero] using!
      ((((hx.const_mul 0.52).mul hY).div_const 0.818).sub ht)

theorem mid_projection {U : Set ℝ} {I : ℝ → Set ℝ} {S R r : ℝ}
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hr : 9 ≤ r) :
    let b := (volume.restrict U).real {y | 0 < height 0.173 (I y)}
    midAreaPrice r U I ≤ 1+b^2 := by
  intro b
  let V := ∫ y in U, height 0.173 (I y)
  let T := rawT2 b 5 (volume.restrict U) (fun y => height 0.173 (I y))
  let C := 1-midAreaPrice r U (firstRowsAt 0.173 I)
  obtain ⟨hh,hh₂,hD,hs'⟩ := mid_coefficients_limit (p := 5) (by norm_num)
  have ht := ((((tendsto_const_nhds (x := 1-midAreaPrice r U I)).sub
    (hh.mul_const C)).add (hD.mul_const (b^2))).sub (hh₂.mul_const T)).add (hs'.mul_const V)
  have he : 0 ≤ 1-midAreaPrice r U I-0*C+1*b^2-0*T+0*V := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (2.05:ℝ)] with z hz
    exact mid_tall_plane hU hlen hS hUs hR hs hI hr (by norm_num) hz rfl
  linarith only [he]

end JointEntropy

