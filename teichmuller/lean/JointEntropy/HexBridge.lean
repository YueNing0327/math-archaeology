import JointEntropy.HexBridgeBound

/-! six-large.md §1. The unscaled charge multiplier T is used for the
refined kernel; only the old kernel receives the factor (1-R)/γ. -/
noncomputable section
namespace JointEntropy.Hex

namespace Tall
def gamma (p : ℝ) := 1-1/p
def x (η p z : ℝ) := (η*11.70/z)^p
def tau (p z : ℝ) := (1/z)^p
def X (p z : ℝ) := (1+tau p z)^gamma p
def Y (η p z : ℝ) := X p z / (1+x η p z)^gamma p
def R (η p z : ℝ) := (1+1/x η p z)^(-gamma p)
def D (η p z : ℝ) := 0.35*X p z + 0.65*Y η p z
def h (p z : ℝ) := (X p z/z - tau p z)/gamma p
def T (p z : ℝ) := 0.65*11.70*X p z/z
def s (η p z : ℝ) := 0.65*X p z*x η p z/(η*(1+x η p z)^gamma p)-tau p z
end Tall

open Grid.Refined (plan lossRate capAt)
open Tall (gamma x tau Y R)
variable {p z η x₀ : ℝ}

private theorem gamma_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (t^p)^gamma p = t^p/t := by
  rw [← Real.rpow_mul ht.le, gamma, mul_sub, mul_one,
    mul_one_div_cancel hp.ne', Real.rpow_sub_one ht.ne']

private theorem discount_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (1+1/t^p)^gamma p = (1+t^p)^gamma p / (t^p/t) := by
  have ht' := Real.rpow_pos_of_pos ht p
  rw [show 1+1/t^p = (1+t^p)/t^p by field_simp; ring,
    Real.div_rpow (by positivity) ht'.le, gamma_power hp ht]

private theorem base_coefficients (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = Tall.h p z ∧ 1 / midShortQ p z = Tall.X p z / z ∧
    midShortR p z / midShortQ p z = tau p z := by
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hq : 1 / midShortQ p z = Tall.X p z / z := by
    change 1/(z^p*(1+z^p)^(-gamma p)) = Tall.X p z / z
    rw [Tall.X, ht, discount_power (zero_lt_one.trans hp) hz, Real.rpow_neg (by positivity)]
    field_simp
  have hr : midShortR p z / midShortQ p z = tau p z := by
    have hr₀ : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ, ht]
    field_simp
  refine ⟨?_, hq, hr⟩
  change (1-midShortR p z)/(gamma p*midShortQ p z) = _
  rw [mul_comm (gamma p), ← div_div, sub_div, hr, hq]
  rfl


theorem base_eq (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = Tall.h p z ∧ lossRate plan p z = Tall.T p z := by
  refine ⟨(base_coefficients hp hz).1, ?_⟩
  change 0.65*11.70/midShortQ p z = _
  rw [div_eq_mul_one_div, (base_coefficients hp hz).2.1, Tall.T, mul_div_assoc]

theorem coefficients_eq (hp : 1 < p) (hz : 0 < z) (hη : 0 < η) :
    capAt plan η p z = 1/x η p z ∧ wideD η p z = Tall.D η p z ∧
    wideS η p z = Tall.s η p z := by
  obtain ⟨_,hq,hr⟩ := base_coefficients hp hz
  have hp0 := zero_lt_one.trans hp
  have hxp : 0 < x η p z := by unfold x; positivity
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hcap : capAt plan η p z = 1/x η p z := by
    change z^p/(η*11.70)^p = _
    rw [x, Real.div_rpow (by positivity) hz.le, one_div, inv_div]
  refine ⟨hcap, ?_, ?_⟩
  · rw [wideD, Grid.Adaptive.D₀, ite_eq_right hη.ne']
    change (1-0.65)*(1+1/z^p)^gamma p +
      0.65*((1+1/z^p)/(1+x η p z))^gamma p = _
    rw [Tall.D, Y, Tall.X, ht, Real.div_rpow (by positivity) (by positivity)]
    ring
  · have hR : (1+capAt plan η p z)^(-gamma p) =
        x η p z / (η*11.70/z) / (1+x η p z)^gamma p := by
      rw [hcap, x, Real.rpow_neg (by positivity),
        discount_power hp0 (by positivity : 0 < η*11.70/z), inv_div]
    change (0.65*11.70*(1+capAt plan η p z)^(-gamma p)-midShortR p z)/midShortQ p z = _
    rw [sub_div, hr, div_eq_mul_one_div (0.65*11.70*_), hq, Tall.s, hR]
    field_simp

theorem weight_false (hp : 1 < p) (hz : 0 < z) (η : ℝ) :
    weight false η p z = Tall.T p z := by
  rw [weight, (base_eq hp hz).2]
  exact mul_one _

theorem weight_true (hp : 1 < p) (hz : 0 < z) (hη : 0 < η) :
    weight true η p z = Tall.T p z*(1-R η p z)/gamma p := by
  rw [weight, (base_eq hp hz).2, (coefficients_eq hp hz hη).1, mul_div_assoc]
  rfl

theorem weight_true_zero (hp : 1 < p) (z : ℝ) :
    weight true 0 p z = 0 := by
  simp [weight, factor, capAt, Real.zero_rpow (zero_lt_one.trans hp).ne', Grid.disc]

/-- The infinite cutoff is encoded by η=0. Here the active kernel cap is zero. -/
theorem coefficients_zero_tall (hp : 1 < p) (hz : 0 < z) :
    capAt plan 0 p z = 0 ∧ wideD 0 p z = 0.35*Tall.X p z ∧
    wideS 0 p z = Tall.T p z-tau p z := by
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hX : Tall.X p z = X p z := by rw [Tall.X, ht]; rfl
  rw [wideD, wideS, (coefficients_zero hp hz).1, (coefficients_zero hp hz).2, Tall.T, hX, ht]
  refine ⟨?_, ?_, rfl⟩
  · rw [capAt, zero_mul, Real.zero_rpow (zero_lt_one.trans hp).ne', div_zero]
  · unfold D; ring

private theorem factor_mono {y r : ℝ} (hr : r ≤ 1) (hx : 0 < x₀) (hxy : x₀ ≤ y) :
    x₀ / (1+x₀)^r ≤ y / (1+y)^r := by
  have hy := hx.trans_le hxy
  have h₁ : 1 ≤ (1+y)/(1+x₀) :=
    (one_le_div (by positivity : 0 < 1+x₀)).mpr (add_le_add_right hxy _)
  have h₂ : (1+y)/(1+x₀) ≤ y/x₀ := by
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith only [hxy]
  have h := (Real.rpow_le_self_of_one_le h₁ hr).trans h₂
  rw [Real.div_rpow (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hx] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm x₀]
  exact h

/-- In the finite-scale window verifier, use the same lower endpoint of x
in the numerator and denominator before rounding down. -/
theorem tall_s_lower (hp : 1 < p) (hz : 0 < z) (hη : 0 < η)
    (hx : 0 < x₀) (hx' : x₀ ≤ x η p z) :
    0.65*Tall.X p z*x₀/(η*(1+x₀)^gamma p) - tau p z ≤ Tall.s η p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : gamma p ≤ 1 := sub_le_self _ (by positivity)
  have hX : 0 < Tall.X p z := by unfold Tall.X tau; positivity
  unfold Tall.s
  refine sub_le_sub ?_ le_rfl
  calc
    _ = 0.65*Tall.X p z/η * (x₀ / (1+x₀)^gamma p) := by ring
    _ ≤ 0.65*Tall.X p z/η * (x η p z / (1+x η p z)^gamma p) :=
      mul_le_mul_of_nonneg_left (factor_mono hγ hx hx') (by positivity)
    _ = _ := by ring

end JointEntropy.Hex
end
