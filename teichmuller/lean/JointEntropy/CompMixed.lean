import JointEntropy.CompDefs

/-! Continuous mixed criterion for frozen-label compression, allowing
every intermediate prefix step. No sampled curvature enters the estimate. -/

noncomputable section
namespace JointEntropy.Comp
open Set

variable {u m a b d : ℝ}

/-- At the upper model slope the deficit (left minus right) is increasing
in either argument. This replaces a four-corner interpolation. -/
private theorem mixed_coefficient {y : ℝ}
    (hu : u ∈ Icc (0:ℝ) 0.6932) (hy : y ∈ Icc (0:ℝ) (1+(0.173+u))) :
    0 ≤ 0.377 + 0.153*y + midRequired u*(1-y) := by
  rcases le_total y 1 with h | h
  · have hp : 0 ≤ midRequired u := le_max_left _ _
    linarith only [hy.1, mul_nonneg hp (sub_nonneg.mpr h)]
  · have hp : midRequired u ≤ 0.751 :=
      (midRequired_mono hu (right_mem_Icc.mpr (by norm_num)) hu.2).trans
        (by norm_num [midRequired])
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h), hy.2, hu.2]

private theorem mixed_corner (hu : 0 ≤ u) :
    let z := 1 + (0.173+u)
    (z+z-1)*0.377 + z*z*0.153 ≤ 1 + midRequired u*(1-z)*(1-z) := by
  intro z
  have h : (0.153*(1+(0.173+u))^2 + (1+2*(0.173+u))*0.377 - 1)/(0.173+u)^2
      ≤ midRequired u := le_max_right _ _
  have hw : 0 < 0.173+u := by positivity
  unfold z
  linarith only [(div_le_iff₀ (sq_pos_of_pos hw)).mp h]

theorem mixed_model {u m a b d : ℝ} (hu : u ∈ Icc 0 (Real.log 2))
    (hm : m ∈ Icc (-0.30:ℝ) 0.377) (hd : d ∈ Icc (0:ℝ) 0.153)
    (ha : Step a) (hb : Step b) :
    let x := 1+u-a
    let y := 1+u-b
    (x+y-1)*m + x*y*d ≤ 1 + midRequired u*(1-x)*(1-y) := by
  intro x y
  let z := 1 + (0.173+u)
  have hu' : u ∈ Icc (0:ℝ) 0.6932 := ⟨hu.1, by linarith only [hu.2, Real.log_two_lt_d9]⟩
  have hstep {s : ℝ} (hs : Step s) : 1+u-s ∈ Icc (0:ℝ) z := by
    unfold z
    exact ⟨by linarith only [hu.1, hs.2, Real.log_two_lt_d9], by linarith only [hs.1]⟩
  have hx : x ∈ Icc (0:ℝ) z := hstep ha
  have hy : y ∈ Icc (0:ℝ) z := hstep hb
  have hxy := mul_le_mul_of_nonneg_left hd.2 (mul_nonneg hx.1 hy.1)
  rcases le_total 1 (x+y) with h | h
  · have hm' := mul_le_mul_of_nonneg_left hm.2 (sub_nonneg.mpr h)
    have hz : z ∈ Icc (0:ℝ) z := right_mem_Icc.mpr (hx.1.trans hx.2)
    have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (mixed_coefficient hu' hy)
    have h₂ := mul_nonneg (sub_nonneg.mpr hy.2) (mixed_coefficient hu' hz)
    have hc : (z+z-1)*0.377 + z*z*0.153 ≤ 1 + midRequired u*(1-z)*(1-z) :=
      mixed_corner hu.1
    linarith only [hxy, hm', h₁, h₂, hc]
  · have hx' : x ≤ 1 := by linarith only [h, hy.1]
    have hy' : y ≤ 1 := by linarith only [h, hx.1]
    have hm' := mul_le_mul_of_nonpos_left hm.1 (sub_nonpos.mpr h)
    have hp : 0 ≤ midRequired u := le_max_left _ _
    have hr := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hx')) (sub_nonneg.mpr hy')
    have hz := (mul_le_of_le_one_right hx.1 hy').trans hx'
    linarith only [hm', hxy, hr, hz, hx.1, hy.1]

theorem mixed {u m a b : ℝ} (hu : u ∈ Icc 0 (Real.log 2))
    (hm : m ∈ Icc (0:ℝ) 0.377) (ha : Step a) (hb : Step b) :
    let x := 1+u-a
    let y := 1+u-b
    (x+y-1)*m + x*y*0.153 ≤ 1 + midRequired u*(1-x)*(1-y) :=
  mixed_model hu ⟨by linarith only [hm.1], hm.2⟩ ⟨by norm_num, le_rfl⟩ ha hb

end JointEntropy.Comp
end
