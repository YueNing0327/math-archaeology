import Fawzi.AChartOrig
import Fawzi.AChartInt
import Fawzi.ABody
import Fawzi.AValue
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Exact leading support gaps of the two contact constructions

No uniqueness, differentiability, or continuity of a choice of maximizers
is assumed. For the upper bound we only drop the negative square after
using positivity of the gap to locate the maximizing parameter to o(t).
-/

open Filter Topology Asymptotics

namespace Fawzi.A

/-- The displacement penalty forces the same first-order parameter as in
the lower witness, for *any* maximizing choice. -/
theorem support_displacement_limit {D : ℕ} (hD : 4 ≤ D) {c : ℝ} (hc : 0 < c)
    {x : ℝ → ℝ} (hx : Tendsto x (𝓝[≠] 0) (𝓝 0))
    (hpay : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (x t - c*t)^2 ≤ |x t|^D) :
    Tendsto (fun t => x t / t) (𝓝[≠] 0) (𝓝 c) := by
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |x t| ≤ 1/2 :=
    (hx.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/2)).mono fun _ h => h.le
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun t => |x t| * (2*c)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hx.abs.mul (tendsto_const_nhds (x := 2*c))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_mem_nhdsWithin, hsmall, hpay] with t ht hsm hp
  have hn : t ≠ 0 := ht
  have hbound := displacement_bound hD hc hsm hp
  have hfour := pow_le_pow_of_le_one (abs_nonneg (x t)) (by linarith) hD
  have hs : |x t - c*t| ≤ |x t| ^ 2 :=
    abs_le_of_sq_le_sq ((hp.trans hfour).trans_eq (by ring)) (sq_nonneg _)
  rw [Real.dist_eq, show x t/t - c = (x t - c*t)/t by field_simp, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  linarith only [hs, mul_le_mul_of_nonneg_left hbound (abs_nonneg (x t))]

/-- Pull the cost expansion back along any first-order parameter x(t). -/
theorem cost_along_parameter {D : ℕ} (heven : Even D) {c K : ℝ} (hc : 0 < c)
    {g x : ℝ → ℝ}
    (hgain : (fun y : ℝ => y^2 - g y - K * (y/2)^D) =o[𝓝 0] (fun y : ℝ => |y|^D))
    (hx : Tendsto x (𝓝[≠] 0) (𝓝 0))
    (hr : Tendsto (fun t => x t / t) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => (x t ^ 2 - g (x t)) / t^D) (𝓝[≠] 0) (𝓝 (K * (c/2)^D)) := by
  have herr := (hgain.tendsto_div_nhds_zero.comp hx).mul (hr.pow D)
  have h := herr.add ((tendsto_const_nhds (x := K)).mul ((hr.div_const 2).pow D))
  rw [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin, hr.eventually (lt_mem_nhds hc)] with t ht hr'
  have ht0 : t ≠ 0 := ht
  have hx0 : x t ≠ 0 := by
    intro hz
    have hpos : 0 < x t / t := hr'
    simp [hz] at hpos
  simp only [Function.comp_apply, heven.pow_abs, div_pow]
  field_simp
  ring

theorem expansion_of_normalized_limit {D : ℕ} (hd : 0 < D) (heven : Even D)
    {A B : ℝ} {Δ : ℝ → ℝ} (h0 : Δ 0 = 0)
    (h : Tendsto (fun t => Δ t / t^D) (𝓝[≠] (0:ℝ)) (𝓝 (A * B^D))) :
    (fun t => Δ t - A * (B*t)^D) =o[𝓝 0] (fun t : ℝ => |t|^D) := by
  refine (isLittleO_iff_tendsto ?_).mpr ?_
  · intro t ht
    have ht0 : t = 0 := abs_eq_zero.mp (eq_zero_of_pow_eq_zero ht)
    simp [ht0, h0, zero_pow hd.ne']
  · have hl := h.sub (tendsto_const_nhds (x := A * B^D))
    rw [sub_self] at hl
    conv => arg 2; rw [← nhdsNE_sup_pure (0 : ℝ)]
    rw [tendsto_sup]
    constructor
    · apply hl.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [heven.pow_abs, mul_pow, ← mul_assoc, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero D ht0)]
    · simpa only [h0, abs_zero, zero_pow hd.ne', div_zero] using
        tendsto_pure_nhds (fun t : ℝ => (Δ t - A * (B*t)^D) / |t|^D) 0

/-- Abstract squeeze for weighted support gaps. Note the upper coefficient
needs to converge too: a mere uniform bound is insufficient here. -/
theorem support_squeeze_limit {D : ℕ} (hD : 4 ≤ D) (heven : Even D)
    {c K : ℝ} (hc : 0 < c) {g x w Δ : ℝ → ℝ}
    (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hlocal : ∀ᶠ ξ in 𝓝 (0 : ℝ), ξ ^ 2 - g ξ ≤ |ξ| ^ D)
    (hgain : (fun y : ℝ => y^2 - g y - K * (y/2)^D) =o[𝓝 0] (fun y : ℝ => |y|^D))
    (hx : Tendsto x (𝓝[≠] 0) (𝓝 0)) (hw : Tendsto w (𝓝[≠] 0) (𝓝 (2/c^2)))
    (hpos : ∀ᶠ t in 𝓝[≠] 0, 0 < Δ t)
    (hlower : ∀ᶠ t in 𝓝[≠] 0, 2/(c^2 + g (c*t)) * ((c*t)^2 - g (c*t)) ≤ Δ t)
    (hupper : ∀ᶠ t in 𝓝[≠] 0, Δ t ≤ w t * (x t ^ 2 - g (x t) - (x t - c*t)^2)) :
    Tendsto (fun t => Δ t / t^D) (𝓝[≠] (0:ℝ)) (𝓝 (2/c^2 * K * (c/2)^D)) := by
  have hwpos : ∀ᶠ t in 𝓝[≠] 0, 0 < w t :=
    hw.eventually (lt_mem_nhds (by positivity : 0 < 2/c^2))
  have hpay : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (x t - c*t)^2 ≤ |x t|^D := by
    filter_upwards [hx.eventually hlocal, hpos, hupper, hwpos] with t ht hp hu hwt
    exact (sub_pos.mp ((mul_pos_iff_of_pos_left hwt).mp (hp.trans_le hu))).le.trans ht
  have hr := support_displacement_limit hD hc hx hpay
  have hub := hw.mul (cost_along_parameter heven hc hgain hx hr)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hct : Tendsto (fun t => c*t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul ht
  have hcr : Tendsto (fun t => c*t/t) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t hne
    exact (mul_div_cancel_right₀ c (show t ≠ 0 from hne)).symm
  have hlw : Tendsto (fun t => 2/(c^2 + g (c*t))) (𝓝[≠] 0) (𝓝 (2/c^2)) := by
    have hadd := (tendsto_const_nhds (x := c^2)).add (hg.comp hct)
    rw [add_zero] at hadd
    exact (tendsto_const_nhds (x := (2:ℝ))).div hadd (by positivity)
  have hlo := hlw.mul (cost_along_parameter heven hc hgain hct hcr)
  rw [mul_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hub ?_ ?_
  · filter_upwards [hlower] with t hlt
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlt (heven.pow_nonneg t)
  · filter_upwards [hupper, hwpos] with t hut hwt
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hut.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sq_nonneg _)) hwt.le)) (heven.pow_nonneg t)

/-- Exact order and coefficient under the rational polar support parametrization.
The support is taken over the full body, not a postulated plane optimum. -/
theorem contactChart_leading {ι : Type} [Fintype ι] {S : Set (ι → ℝ)} (hS : IsCompact S)
    {e f : ι → ℝ} {c b K : ℝ} (hc : 0 < c) {g : ℝ → ℝ} {z : ι → ℝ}
    (hchart : ContactChart S (dotProduct e) (dotProduct f) c b g z)
    {D : ℕ} (hD : 4 ≤ D) (heven : Even D) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hlocal : ∀ᶠ ξ in 𝓝 (0 : ℝ), ξ ^ 2 - g ξ ≤ |ξ| ^ D ∧ (ξ ≠ 0 → 0 < ξ ^ 2 - g ξ))
    (hgain : (fun y : ℝ => y^2 - g y - K * (y/2)^D) =o[𝓝 0] (fun y : ℝ => |y|^D)) :
    (fun t : ℝ => support S (fun i => 2*t*e i + (1-t^2)*f i) - (1+t^2 - b*(1-t^2)) -
      2/c^2 * K * ((c/2)*t)^D) =o[𝓝 0] (fun t : ℝ => |t| ^ D) := by
  let X := dotProduct e
  let V := dotProduct f
  let n (t : ℝ) := fun i => 2*t*e i + (1-t^2)*f i
  let F (t : ℝ) (y : ι → ℝ) := 2*t*X y + (1-t^2)*V y
  let Δ (t : ℝ) := support S (n t) - (1+t^2 - b*(1-t^2))
  have hX : Continuous X := continuous_const.dotProduct continuous_id
  have hV : Continuous V := continuous_const.dotProduct continuous_id
  have hF : Continuous (fun p : ℝ × (ι → ℝ) => F p.1 p.2) := by
    unfold F
    fun_prop
  have hmajor (t : ℝ) (y : ι → ℝ) (hy : y ∈ S) : F t y ≤ support S (n t) :=
    (direction_dot e f y t).symm.trans_le (dotProduct_le_support hS _ hy)
  choose p hp he using fun t => support_attained hS ⟨z, hchart.mem⟩ (n t)
  have hval (t : ℝ) : F t (p t) = support S (n t) :=
    (direction_dot e f (p t) t).symm.trans (he t)
  have hstrict : ∀ y ∈ S, y ≠ z → F 0 y < F 0 z := by
    intro y hy hn
    simpa [F, V] using hchart.strict y hy hn
  have hmax (t : ℝ) : IsMaxOn (F t) S (p t) :=
    fun y hy => (hmajor t y hy).trans_eq (hval t).symm
  have h0 : Δ 0 = 0 := by
    have hge := hmax 0 hchart.mem
    have hz : p 0 = z := by
      by_contra hne
      exact (not_lt.mpr hge) (hstrict _ (hp 0) hne)
    unfold Δ
    rw [← hval, hz]
    simp [F, V, hchart.vertical]
  have hp0 : Tendsto p (𝓝[≠] 0) (𝓝 z) :=
    tendsto_nhdsWithin_of_tendsto_nhds (maximizing_tendsto hS hF hchart.mem hstrict hp hmax)
  let x := fun t => chartX c b (X (p t)) (V (p t))
  let w := fun t => (1 + (V (p t) + b)) / c^2
  have hden : 0 < 1 + (V z + b) := by unfold V; rw [hchart.vertical]; linarith
  have hcont : Continuous (fun y => 1 + (V y + b)) := by fun_prop
  have hx : Tendsto x (𝓝[≠] 0) (𝓝 0) := by
    have hxc : ContinuousAt (fun y => chartX c b (X y) (V y)) z :=
      (continuous_const.mul hX).continuousAt.div hcont.continuousAt hden.ne'
    have hx' : Tendsto x (𝓝[≠] 0) (𝓝 (chartX c b (X z) (V z))) := hxc.tendsto.comp hp0
    rw [show chartX c b (X z) (V z) = 0 by simp [chartX, X, hchart.horizontal]] at hx'
    exact hx'
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 (2/c^2)) := by
    have hw' : Tendsto w (𝓝[≠] 0) (𝓝 ((1+(V z+b))/c^2)) :=
      ((hcont.tendsto z).comp hp0).div_const _
    rw [show 1 + (V z + b) = 2 by unfold V; rw [hchart.vertical]; ring] at hw'
    exact hw'
  have hpos : ∀ᶠ t in 𝓝[≠] 0, 0 < Δ t :=
    (contactChart_support hS hc hchart hD hlocal).mono fun _ h => h.1
  refine expansion_of_normalized_limit (Δ := Δ) (by omega) heven h0
    (support_squeeze_limit hD heven hc hg (hlocal.mono fun _ h => h.1) hgain hx hw hpos ?_ ?_)
  · have hct : Tendsto (fun t : ℝ => c * t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds
          (s := ({0}ᶜ : Set ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ))))
    filter_upwards [hct.eventually hchart.feasible] with t ht
    obtain ⟨hgn, y, hy, hxy, hvy⟩ := ht
    have hd : 0 < c^2 + g (c*t) := add_pos_of_pos_of_nonneg (by positivity) hgn
    have hpro := projected_gap b (c*t) t hd.ne'
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hpro
    rw [← hpro, ← hxy, ← hvy]
    exact sub_le_sub_right (hmajor t y hy) _
  · have hde : ∀ᶠ y in 𝓝 z, 0 < 1 + (V y + b) :=
      continuousAt_const.eventually_lt hcont.continuousAt hden
    filter_upwards [hp0.eventually hchart.optimal, hp0.eventually hde] with t hop hd
    have hwt : 0 < w t := div_pos hd (by positivity)
    unfold Δ
    rw [← hval]
    unfold F
    rw [chart_gap _ _ hc hd.ne']
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sub_le_sub_left (hop (hp t)) _) _) hwt.le

/-- Formula (11) for the actual original pencil, with D = 2^(a²+1). -/
theorem original_support_expansion {a : ℕ} (ha : 0 < a) :
    (fun t : ℝ => support (setOrig a) (fun i => 2*t*eOrig a i + (1-t^2)*fOrig a i) -
      (1+t^2 - (31/33)*(1-t^2)) - 3/8 * (2*t)^(2^(a^2+1))) =o[𝓝 0]
        (fun t : ℝ => |t| ^ (2^(a^2+1))) := by
  obtain ⟨φ, h0, ht, hz, hm⟩ := grid_minimum a false (1/4)
  obtain ⟨z, hchart⟩ := contactChart_orig ha h0 ht hz hm
  have hval := grid_zero_cost ha (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (integral := false) ht (hz.mono fun _ h => h.1)
  have hD : 4 ≤ 2 ^ (a * a + 1) := by
    have hp : 1 ≤ a * a := Nat.mul_pos ha ha
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a*a+1 by omega)
  have heven : Even (2 ^ (a*a+1)) := ⟨2^(a*a), by rw [pow_succ, mul_two]⟩
  have h := contactChart_leading (bodyOrig ha).1 (by norm_num) hchart hD heven
    (gridCost_tendsto_zero ht _) hval.1 hval.2
  rw [show (2:ℝ)/4^2 * (4*(1-1/4)) = 3/8 by norm_num,
    show (4:ℝ)/2 = 2 by norm_num] at h
  simpa only [sq] using h

/-- The §7 support expansion for the single integer block. -/
theorem integer_support_expansion {a : ℕ} (ha : 0 < a) :
    (fun t : ℝ => support (setInt a) (fun i => 2*t*eInt a i + (1-t^2)*fInt a i) -
      (1+t^2) - 8 * (t/2)^(2^(a^2+1))) =o[𝓝 0]
        (fun t : ℝ => |t| ^ (2^(a^2+1))) := by
  obtain ⟨φ, h0, ht, hz, hm⟩ := grid_minimum a true 0
  obtain ⟨z, hchart⟩ := contactChart_int ha h0 ht hz hm
  have hval := grid_zero_cost ha (le_refl (0:ℝ)) zero_lt_one
    (integral := true) ht (hz.mono fun _ h => h.1)
  have hD : 4 ≤ 2 ^ (a * a + 1) := by
    have hp : 1 ≤ a * a := Nat.mul_pos ha ha
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a*a+1 by omega)
  have heven : Even (2 ^ (a*a+1)) := ⟨2^(a*a), by rw [pow_succ, mul_two]⟩
  have h := contactChart_leading (bodyInt ha).1 (by norm_num) hchart hD heven
    (gridCost_tendsto_zero ht _) hval.1 hval.2
  rw [show (2:ℝ)/1^2 * (4*(1-0)) = 8 by norm_num] at h
  simpa only [sq, zero_mul, sub_zero, one_div, inv_mul_eq_div] using h

end Fawzi.A
