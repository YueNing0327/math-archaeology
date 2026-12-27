import JointEntropy.SeptDefs

/-! seven-next.md §4. The finite scale uses ηA in the argument x, but
the physical price still uses A. At η = 0 the adaptive definition codes
the infinite cutoff and must be evaluated separately. -/
noncomputable section
namespace JointEntropy.Sept

namespace Tall
def gamma (p : ℝ) := 1-1/p
def x (η p z : ℝ) := (η*11.14/z)^p
def tau (p z : ℝ) := (1/z)^p
def X (p z : ℝ) := (1+tau p z)^gamma p
def Y (η p z : ℝ) := X p z / (1+x η p z)^gamma p
def R (η p z : ℝ) := (1+1/x η p z)^(-gamma p)
def D (η p z : ℝ) := 0.30*X p z + 0.70*Y η p z
def h (p z : ℝ) := (X p z/z - tau p z)/gamma p
def h₂ (η p z : ℝ) := 0.70*11.14*(1-R η p z)*X p z/(gamma p*z)
def s (η p z : ℝ) := 0.70*x η p z*Y η p z/η - tau p z
end Tall

open Grid.Adaptive
open Tall (gamma x tau X Y R)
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
    midShortH p z = Tall.h p z ∧ 1 / midShortQ p z = X p z / z ∧
    midShortR p z / midShortQ p z = tau p z := by
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hq : 1 / midShortQ p z = X p z / z := by
    change 1/(z^p*(1+z^p)^(-gamma p)) = X p z / z
    rw [X, ht, discount_power (zero_lt_one.trans hp) hz, Real.rpow_neg (by positivity)]
    field_simp
  have hr : midShortR p z / midShortQ p z = tau p z := by
    have hr₀ : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ, ht]
    field_simp
  refine ⟨?_, hq, hr⟩
  change (1-midShortR p z)/(gamma p*midShortQ p z) = _
  rw [mul_comm (gamma p), ← div_div, sub_div, hr, hq]
  rfl

/-- Rewrite the physical four coefficients for every strictly positive cutoff parameter. -/
theorem coefficients_eq (hp : 1 < p) (hz : 0 < z) (hη : 0 < η) :
    midShortH p z = Tall.h p z ∧ H₂ plan η p z = Tall.h₂ η p z ∧
    D₀ plan η p z = Tall.D η p z ∧ S plan η p z = Tall.s η p z := by
  obtain ⟨hh,hq,hr⟩ := base_coefficients hp hz
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hX : 0 < X p z := by unfold X tau; positivity
  have hxp : 0 < x η p z := by unfold x; positivity
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hrΛ : R₂ plan η p z = R η p z := by
    change (1+z^p/(η*11.14)^p)^(-gamma p) = R η p z
    rw [R, x, Real.div_rpow (by positivity) hz.le, one_div, inv_div]
  have hR : R η p z = x η p z / (η*11.14/z) / (1+x η p z)^gamma p := by
    rw [R, x, Real.rpow_neg (by positivity),
      discount_power hp0 (by positivity : 0 < η*11.14/z), inv_div]
  refine ⟨hh, ?_, ?_, ?_⟩
  · change 0.70*11.14*(1-R₂ plan η p z)/(gamma p*midShortQ p z) = _
    rw [hrΛ, mul_comm (gamma p), ← div_div, div_eq_mul_one_div
      (0.70*11.14*(1-R η p z)), hq, Tall.h₂]
    field_simp
  · rw [D₀, ite_eq_right hη.ne']
    change (1-0.70)*(1+1/z^p)^gamma p +
      0.70*((1+1/z^p)/(1+x η p z))^gamma p = _
    rw [Tall.D, Y, X, ht, Real.div_rpow (by positivity) (by positivity)]
    ring
  · change (0.70*11.14*R₂ plan η p z-midShortR p z)/midShortQ p z = _
    rw [sub_div, hr, hrΛ, div_eq_mul_one_div (0.70*11.14*R η p z), hq, Tall.s]
    rw [hR, Y]
    field_simp

/-- Infinite cutoff: the vanishing second height does not erase its contribution to S. -/
theorem coefficients_zero_tall (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = Tall.h p z ∧ H₂ plan 0 p z = 0 ∧
    D₀ plan 0 p z = 0.30*X p z ∧ S plan 0 p z = 0.70*11.14*X p z/z - tau p z := by
  obtain ⟨hh,hq,hr⟩ := base_coefficients hp hz
  have hrΛ : R₂ plan 0 p z = 1 := by
    rw [R₂, zero_mul, Real.zero_rpow (zero_lt_one.trans hp).ne', div_zero, add_zero,
      Real.one_rpow]
  refine ⟨hh, ?_, ?_, ?_⟩
  · rw [H₂, hrΛ, sub_self, mul_zero, zero_div]
  · rw [D₀, ite_eq_left rfl, add_zero, X, tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
    change (1-0.70)*(1+1/z^p)^gamma p = _
    ring
  · change (0.70*11.14*R₂ plan 0 p z-midShortR p z)/midShortQ p z = _
    rw [sub_div, hr, hrΛ, mul_one, div_eq_mul_one_div (0.70*11.14), hq]
    ring

theorem coefficients_zero (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = Tall.h p z ∧ H₂ plan 0 p z = 0 ∧
    D₀ plan 0 p z = D p z ∧ S plan 0 p z = s p z := by
  obtain ⟨hh,h₂,hD,hs⟩ := coefficients_zero_tall hp hz
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  unfold X at hD hs
  rw [ht] at hD hs
  exact ⟨hh,h₂,hD,hs⟩

theorem tail_coefficients_eq (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = tailH p z ∧ H₂ plan 0.55 p z = tailH₂ p z ∧
    D₀ plan 0.55 p z = tailD p z ∧ S plan 0.55 p z = tailS p z :=
  coefficients_eq hp hz (by norm_num : (0:ℝ) < 0.55)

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
    0.70*X p z*x₀/(η*(1+x₀)^gamma p) - tau p z ≤ Tall.s η p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : gamma p ≤ 1 := sub_le_self _ (by positivity)
  have hX : 0 < X p z := by unfold X tau; positivity
  unfold Tall.s Y
  refine sub_le_sub ?_ le_rfl
  calc
    _ = 0.70*X p z/η * (x₀ / (1+x₀)^gamma p) := by ring
    _ ≤ 0.70*X p z/η * (x η p z / (1+x η p z)^gamma p) :=
      mul_le_mul_of_nonneg_left (factor_mono hγ hx hx') (by positivity)
    _ = _ := by ring

end JointEntropy.Sept
end
