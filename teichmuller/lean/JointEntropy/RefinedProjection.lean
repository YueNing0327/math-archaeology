import JointEntropy.RefinedDefs
import JointEntropy.MidBridge

/-! six-next.md §3. The selected cutoff and majorant may both depend on z.
Uniform upper bounds remove these witnesses before taking the limit. -/
open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Grid.Refined
open Adaptive (Plan D₀ S R₂)
open MidTall (tau X)
variable {w : Plan} {p η z : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

/-- Testing the fitted kernel at zero makes the charge nonnegative. The
width is allowed to vanish: division by zero then gives the argument zero. -/
theorem rawCharge_nonneg {K : ℝ → ℝ} {ξ : ℝ} (hξ : 0 ≤ ξ) (hk : Fits p ξ K)
    (δ : Measure ℝ) [IsFiniteMeasure δ] (v : ℝ → ℝ) :
    0 ≤ rawCharge K (level δ v 0) δ v := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have hb : 0 ≤ level δ v 0 := measureReal_nonneg
  have hsub : level δ v t ≤ level δ v 0 :=
    measureReal_mono (fun _ hy => (mem_Ioi.mp ht).trans hy)
  have hu : level δ v t / level δ v 0 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg hb, div_le_one_of_le₀ hsub hb⟩
  have h := hk.2.2 _ hu 0 ⟨le_rfl,hξ⟩
  rw [zero_mul, sub_self, mul_zero] at h
  exact mul_nonneg hb h

private theorem invQ (hp : 1 < p) (hz : 0 < z) :
    1 / midShortQ p z = X p z / z := by
  have hp0 := zero_lt_one.trans hp
  have hg : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hr : midShortR p z / midShortQ p z = tau p z := by
    have hR : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ, tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
    field_simp
  have h := (mid_coefficients_eq hp hz).1
  change (1-midShortR p z)/(midShortGamma p*midShortQ p z) =
    (X p z/z - tau p z)/midShortGamma p at h
  rwa [mul_comm (midShortGamma p), ← div_div, sub_div, hr,
    div_left_inj₀ hg.ne', sub_left_inj] at h

private theorem uniform_bounds (hp : 1 < p) (hz : 0 < z) (hη : 0 ≤ η) (w : Plan) :
    D₀ w η p z ≤ X p z ∧ S w η p z ≤ w.α*w.A*(X p z/z) ∧
    0 ≤ lossRate w p z ∧ 0 ≤ capAt w η p z := by
  have hp0 := zero_lt_one.trans hp
  have hg : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hA := w.pos
  have ha := w.ratio.1
  have hR : 0 ≤ midShortR p z := by unfold midShortR; positivity
  have hq : 0 ≤ midShortQ p z := by unfold midShortQ; positivity
  have hα := mul_nonneg ha hA.le
  refine ⟨?_, ?_, div_nonneg hα hq, by unfold capAt; positivity⟩
  · have ht : tau p z = 1/z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
    have hX : X p z = (1+1/z^p)^midShortGamma p := by rw [X, ht]; rfl
    rw [D₀, hX]
    refine le_trans (b := (1-w.α)*(1+1/z^p)^midShortGamma p +
        w.α*(1+1/z^p)^midShortGamma p) (add_le_add le_rfl ?_) (le_of_eq (by ring))
    split
    · positivity
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) hg.le) ha
  · have hr : R₂ w η p z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hg.le)
    rw [← invQ hp hz, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      ((sub_le_self _ hR).trans (mul_le_of_le_one_right hα hr)) hq

/-- No sign hypothesis is needed on the first layer price deficit:
its coefficient tends to zero. -/
theorem projection (hp : 1 < p) (hlen : volume U = 1)
    (ht : ∀ z : ℝ, 0 < z → ∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧
      Fits p (capAt w η p z) K ∧ 0 ≤ planeBalance w η p z K U I) :
    Hex.areaPrice U I ≤ 1+(Six.badWidth U I)^2 := by
  let b := Six.badWidth U I
  let v := fun y => height 0.157 (I y)
  let V := ∫ y in U, v y
  let C := 1-Hex.areaPrice U (firstRowsAt 0.157 I)
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hV : 0 ≤ V := integral_nonneg fun y => (Hex.height_bounds (I y)).1
  have hp0 := zero_lt_one.trans hp
  have hg : 0 < MidTall.gamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hτ : Tendsto (tau p) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp0.ne'] using!
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).rpow_const (p := p) (Or.inr hp0.le)
  have hX : Tendsto (X p) atTop (𝓝 1) := by
    simpa only [add_zero, Real.one_rpow] using!
      (hτ.const_add 1).rpow_const (p := MidTall.gamma p) (Or.inr hg.le)
  have hh : Tendsto (MidTall.h p) atTop (𝓝 0) := by
    simpa only [sub_zero, zero_div] using!
      ((hX.div_atTop tendsto_id).sub hτ).div_const (MidTall.gamma p)
  have hlim := (((tendsto_const_nhds (x := 1-Hex.areaPrice U I)).sub
    (hh.mul_const C)).add (hX.mul_const (b^2))).add
      (((hX.div_atTop tendsto_id).const_mul (w.α*w.A)).mul_const V)
  have he : 0 ≤ 1-Hex.areaPrice U I-0*C+1*b^2+w.α*w.A*0*V := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    obtain ⟨η,K,hη,hK,h⟩ := ht z hz
    obtain ⟨hD,hs,hL,hcap⟩ := uniform_bounds hp hz hη w
    have hT : 0 ≤ rawCharge K b (volume.restrict U) v :=
      rawCharge_nonneg hcap hK (volume.restrict U) v
    change 0 ≤ 1-Hex.areaPrice U I-midShortH p z*C + D₀ w η p z*b^2 -
      lossRate w p z*rawCharge K b (volume.restrict U) v + S w η p z*V at h
    rw [(mid_coefficients_eq hp hz).1] at h
    exact h.trans (add_le_add ((sub_le_self _ (mul_nonneg hL hT)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (sq_nonneg b))))
        (mul_le_mul_of_nonneg_right hs hV))
  change Hex.areaPrice U I ≤ 1+b^2
  linarith only [he]

end JointEntropy.Grid.Refined
