/-
SPDX-License-Identifier: Apache-2.0
A global moment generating function test, stronger than its second variation.
An exponential tilt never introduces a positive mass outside the old support.
-/
import Variational

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice

variable {C X : Type} [Fintype C] [Fintype X]

def mgf (p : Law X) (z : X → ℝ) (t : ℝ) := p.E (fun x => Real.exp (t*z x))

theorem mgf_pos (p : Law X) (z : X → ℝ) (t : ℝ) : 0 < mgf p z t := by
  obtain ⟨x,hx⟩ := p.positive_atom
  exact p.E_pos (f := fun x => Real.exp (t*z x)) (fun _ => (Real.exp_pos _).le)
    hx (Real.exp_pos _)

@[simp] theorem mgf_zero (p : Law X) (z : X → ℝ) : mgf p z 0 = 1 := by
  simp only [mgf,zero_mul,Real.exp_zero,E_const]

def tilt (p : Law X) (z : X → ℝ) (t : ℝ) : Law X where
  mass x := p.mass x * Real.exp (t*z x) / mgf p z t
  nonneg x := div_nonneg (mul_nonneg (p.nonneg x) (Real.exp_pos _).le) (mgf_pos _ _ _).le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (mgf_pos p z t).ne'

theorem tilt_hits {q : Law X} {A : Finset X} (h : Hits q A) (z : X → ℝ) (t : ℝ) :
    Hits (tilt q z t) A := by
  obtain ⟨x,hx,hp⟩ := h
  exact ⟨x,hx,div_pos (mul_pos hp (Real.exp_pos _)) (mgf_pos _ _ _)⟩

variable [DecidableEq X]

theorem power_tilt {ε : ℝ} (he : 0 < ε) {q : Law X} {A : Finset X} (ha : Hits q A)
    (z : X → ℝ) (t : ℝ) :
    powerSum ε (tilt q z (ε*t)) A =
      powerSum ε q A * mgf (powerRow ε q A ha) z t / mgf q z (ε*t) ^ ε⁻¹ := by
  apply (eq_div_iff (Real.rpow_pos_of_pos (mgf_pos q z (ε*t)) ε⁻¹).ne').mpr
  have hsum : mgf (powerRow ε q A ha) z t = ∑ x ∈ A,
      (q.mass x ^ ε⁻¹ / powerSum ε q A) * Real.exp (t*z x) := by
    simp only [mgf,E,powerRow,ite_mul,zero_mul,sum_ite_mem,univ_inter]
  rw [hsum,powerSum,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have heq : ε*t*z x*ε⁻¹ = t*z x := by field_simp
  simp only [tilt,Real.div_rpow (mul_nonneg (q.nonneg _) (Real.exp_pos _).le)
    (mgf_pos _ _ _).le, Real.mul_rpow (q.nonneg x) (Real.exp_pos _).le, ← Real.exp_mul, heq]
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mgf_pos _ _ _) _).ne',
    ← mul_assoc (powerSum _ _ _),mul_div_cancel₀ _ (powerSum_pos _ ha).ne']

namespace System
variable (s : System C X)

theorem tilted_score {θ : ℝ} (hθ : θ < 1) {q : Law X} (hq : s.Covers q)
    (z : X → ℝ) (t : ℝ) :
    s.score θ (tilt q z ((1-θ)*t)) = s.score θ q + Real.log (mgf q z ((1-θ)*t)) -
      (1-θ) * s.w.E (fun c => Real.log (mgf (s.power θ q hq c) z t)) := by
  have he : 0 < 1-θ := sub_pos.mpr hθ
  have hq' : s.Covers (tilt q z ((1-θ)*t)) := fun c => tilt_hits (hq c) _ _
  rw [score,score,← E_mul,← E_const s.w (Real.log (mgf q z ((1-θ)*t))),← E_add,← E_sub]
  refine s.w.E_congr fun c => ?_
  rw [s.log_norm hθ hq',s.log_norm hθ hq,power_tilt he (hq c)]
  rw [Real.log_div (mul_pos (powerSum_pos _ (hq c)) (mgf_pos _ _ _)).ne'
      (Real.rpow_pos_of_pos (mgf_pos _ _ _) _).ne',
    Real.log_mul (powerSum_pos _ (hq c)).ne' (mgf_pos _ _ _).ne',
    Real.log_rpow (mgf_pos _ _ _)]
  unfold power
  field_simp
  ring

/-- Nonlinear test valid globally, not only for small centered perturbations. -/
theorem log_mgf_test {θ : ℝ} (hθ : θ < 1) {r : Rows C X} (hr : s.Optimal θ r)
    (z : X → ℝ) (t : ℝ) :
    (1-θ) * s.w.E (fun c => Real.log (mgf (r c) z t)) ≤
      Real.log (mgf (s.marginal r) z ((1-θ)*t)) := by
  have hp := s.optimal_marginal hθ.le hr
  have ht : s.Covers (tilt (s.marginal r) z ((1-θ)*t)) :=
    fun c => tilt_hits (hp.1 c) _ _
  have hh := s.price_le_score hθ.le ht
  have he : s.power θ (s.marginal r) hp.1 = r := (s.every_power hθ hr).symm
  have hid := s.tilted_score hθ hp.1 z t
  rw [he,hp.2] at hid
  linarith only [hh,hid]

end System
end SoftPrice
