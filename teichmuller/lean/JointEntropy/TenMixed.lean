import JointEntropy.TenStair
import JointEntropy.CompDefs

/-!
# The continuous mixed criterion for ten-dimensional compression

The coefficient of m after replacing d by Q(m) determines which endpoint
to test. At M = 0.431 the deficit is increasing in each argument, so
the inner corner controls the entire rectangle. If the coefficient is
negative then both x and y are at most one, and m = -1 suffices.
-/

namespace JointEntropy.Ten.Comp
open Set

variable {u x y : ℝ}

private theorem mixed_slope (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hy : y ∈ Icc (0:ℝ) (1+(0.173+u))) :
    0 ≤ 0.431 + 0.1020864*y + midRequired u*(1-y) := by
  rcases le_total y 1 with h | h
  · have hp : 0 ≤ midRequired u := le_max_left _ _
    linarith only [hy.1, mul_nonneg hp (sub_nonneg.mpr h)]
  have hp : midRequired u ≤ 0.711 :=
    (midRequired_mono hu (right_mem_Icc.mpr (by norm_num)) hu.2).trans
      (by norm_num [midRequired])
  linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h), hy.2, hu.2]

private theorem both_inside (hu : 0 ≤ u) :
    let z := 1+(0.173+u)
    (z+z-1)*0.431 + z*z*0.1020864 ≤ 1+midRequired u*(1-z)*(1-z) := by
  intro z
  have h : (0.1020864*(1+(0.173+u))^2 + (1+2*(0.173+u))*0.431 - 1)/(0.173+u)^2
      ≤ midRequired u := le_max_right _ _
  have hw : 0 < 0.173+u := by positivity
  unfold z
  linarith only [(div_le_iff₀ (sq_pos_of_pos hw)).mp h]

private theorem high_model (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hx : x ∈ Icc (0:ℝ) (1+(0.173+u))) (hy : y ∈ Icc (0:ℝ) (1+(0.173+u))) :
    (x+y-1)*0.431 + x*y*0.1020864 ≤ 1 + midRequired u*(1-x)*(1-y) := by
  have hz := right_mem_Icc.mpr (hx.1.trans hx.2)
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (mixed_slope hu hy)
  have h₂ := mul_nonneg (sub_nonneg.mpr hy.2) (mixed_slope hu hz)
  have h₃ := both_inside hu.1
  dsimp only at h₃
  linarith only [h₁, h₂, h₃]

private theorem low_model (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hx : x ∈ Icc (0:ℝ) (1+(0.173+u))) (hy : y ∈ Icc (0:ℝ) (1+(0.173+u)))
    (h : x+y-1-0.5056*x*y ≤ 0) :
    (x+y-1)*(-1) + x*y*0.8256 ≤ 1 + midRequired u*(1-x)*(1-y) := by
  have hx' : x ≤ 1 := by
    have hp : 0 ≤ 1 - 0.5056*x := by linarith only [hx.2, hu.2]
    linarith only [h, mul_nonneg hp hy.1]
  have hy' : y ≤ 1 := by
    have hp : 0 ≤ 1 - 0.5056*y := by linarith only [hy.2, hu.2]
    linarith only [h, mul_nonneg hp hx.1]
  have hp : 0 ≤ midRequired u := le_max_left _ _
  have hr := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hx')) (sub_nonneg.mpr hy')
  linarith only [hr, mul_le_of_le_one_right hx.1 hy', hx.1, hy.1]

/-- ten-compression §2, strengthened to all intermediate prefix steps and
the full model range -1 ≤ m ≤ M. The bound is joint in m and d. -/
theorem mixed_model {u m a b d : ℝ} (hu : u ∈ Icc 0 (Real.log 2))
    (hm : m ∈ Icc (-1:ℝ) 0.431) (hd : d ∈ Icc (0:ℝ) (Q m))
    (ha : JointEntropy.Comp.Step a) (hb : JointEntropy.Comp.Step b) :
    let x := 1+u-a
    let y := 1+u-b
    (x+y-1)*m + x*y*d ≤ 1 + midRequired u*(1-x)*(1-y) := by
  intro x y
  have hu' : u ∈ Icc (0:ℝ) 0.6932 := ⟨hu.1, by linarith only [hu.2, Real.log_two_lt_d9]⟩
  have hstep {s : ℝ} (hs : JointEntropy.Comp.Step s) : 1+u-s ∈ Icc (0:ℝ) (1+(0.173+u)) :=
    ⟨by linarith only [hu.1, hs.2, Real.log_two_lt_d9], by linarith only [hs.1]⟩
  have hx := hstep ha
  have hy := hstep hb
  have hxy : x*y*d ≤ x*y*(0.32-0.5056*m) := by
    rw [← show Q m = 0.32-0.5056*m by unfold Q; ring]
    exact mul_le_mul_of_nonneg_left hd.2 (mul_nonneg hx.1 hy.1)
  rcases le_total 0 (x+y-1-0.5056*x*y) with h | h
  · linarith only [hxy, mul_le_mul_of_nonneg_left hm.2 h, high_model hu' hx hy]
  · linarith only [hxy, mul_le_mul_of_nonpos_left hm.1 h, low_model hu' hx hy h]

end JointEntropy.Ten.Comp
