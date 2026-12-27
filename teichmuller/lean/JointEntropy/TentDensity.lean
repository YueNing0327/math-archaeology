import JointEntropy.FirstDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! actual.md §3: an exact finite positive mixture of tents for the
height-only kernel. The two primitives agree with the respective
integrands at the joining point, even when v = 0 or v = 1. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

def tentDensity (p s : ℝ) : ℝ := (1-1/p)*p*(p+1)*(1-s)^(p-1)

variable {p s v : ℝ}

theorem tentDensity_nonneg (hp : 1 < p) (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ tentDensity p s := by
  have hp0 := zero_lt_one.trans hp
  have hγ := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have hs' := sub_nonneg.mpr hs.2
  unfold tentDensity
  positivity

theorem tentDensity_continuous (hp : 1 < p) : Continuous (tentDensity p) :=
  continuous_const.mul ((continuous_const.sub continuous_id').rpow_const
    (fun _ => .inr (sub_nonneg.mpr hp.le)))

theorem tentDensity_integrable (hp : 1 < p) :
    IntegrableOn (tentDensity p) (Ioo (0:ℝ) 1) volume :=
  (tentDensity_continuous hp).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem tent_density_continuous (hp : 1 < p) (v : ℝ) :
    Continuous (fun s => tent s v * tentDensity p s) := by
  have ht : Continuous (fun s => tent s v) := by unfold tent; fun_prop
  exact ht.mul (tentDensity_continuous hp)

theorem tent_density_integrable (hp : 1 < p) (v : ℝ) :
    IntegrableOn (fun s => tent s v * tentDensity p s) (Ioo (0:ℝ) 1) volume :=
  (tent_density_continuous hp v).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem tent_power (hp : 1 < p) (hs : s ≤ 1) :
    (1-s)^(p-1)*(1-s) = (1-s)^p := by
  rw [← Real.rpow_add_one' (sub_nonneg.mpr hs) (by linarith only [hp] : p-1+1 ≠ 0),
    sub_add_cancel]

private def leftPrim (p v s : ℝ) :=
  (1-v) * (1-1/p) * (p*(1-s)^(p+1) - (p+1)*(1-s)^p)

private def rightPrim (p v s : ℝ) :=
  -(v * (1-1/p) * p) * (1-s)^(p+1)

private theorem left_primitive (hp : 1 < p) (hs : s ≤ v) (hv : v ≤ 1) :
    HasDerivAt (leftPrim p v) (tent s v * tentDensity p s) s := by
  have hd := (hasDerivAt_id' s).const_sub 1
  have hl := (hd.rpow_const (p := p+1) (.inr (by linarith only [hp]))).const_mul p
  have hr := (hd.rpow_const (p := p) (.inr hp.le)).const_mul (p+1)
  convert (hl.sub hr).const_mul ((1-v)*(1-1/p)) using 1
  · rfl
  rw [tent, min_eq_left hs, tentDensity, add_sub_cancel_right, ← tent_power hp (hs.trans hv)]
  ring

private theorem right_primitive (hp : 1 < p) (hs : v ≤ s) (hs' : s ≤ 1) :
    HasDerivAt (rightPrim p v) (tent s v * tentDensity p s) s := by
  have hd := (hasDerivAt_id' s).const_sub 1
  have hr := hd.rpow_const (p := p+1) (.inr (by linarith only [hp]))
  convert hr.const_mul (-(v * (1-1/p) * p)) using 1
  · rfl
  rw [tent, min_eq_right hs, tentDensity, add_sub_cancel_right, ← tent_power hp hs']
  ring

theorem tent_density (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, tent s v * tentDensity p s) = kernel p v := by
  have hi := tent_density_continuous hp v
  have hl : (∫ s in (0:ℝ)..v, tent s v * tentDensity p s) =
      leftPrim p v v - leftPrim p v 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hi.intervalIntegrable _ _)
    intro s hs
    rw [uIcc_of_le hv.1] at hs
    exact left_primitive hp hs.2 hv.2
  have hr : (∫ s in v..1, tent s v * tentDensity p s) =
      rightPrim p v 1 - rightPrim p v v := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hi.intervalIntegrable _ _)
    intro s hs
    rw [uIcc_of_le hv.2] at hs
    exact right_primitive hp hs.1 hs.2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 v)
      (hi.intervalIntegrable v 1), hl, hr]
  unfold leftPrim rightPrim kernel
  rw [sub_zero, sub_self, Real.zero_rpow (by linarith only [hp] : p+1 ≠ 0),
    Real.one_rpow, Real.one_rpow,
    Real.rpow_add_one' (sub_nonneg.mpr hv.2) (by linarith only [hp] : p+1 ≠ 0)]
  ring

end JointEntropy
