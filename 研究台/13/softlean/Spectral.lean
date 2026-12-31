/-
SPDX-License-Identifier: Apache-2.0
The second variation of the global log-mgf test and the variance certificate.
-/
import ExponentialTilt

open Finset Filter RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace SoftPrice

variable {C X : Type} [Fintype C] [Fintype X]

def variance (p : Law X) (z : X → ℝ) := p.E (fun x => (z x)^2) - (p.E z)^2

theorem variance_centered (p : Law X) (z : X → ℝ) :
    variance p z = p.E (fun x => (z x - p.E z)^2) := by
  have h (x) : (z x - p.E z)^2 = (z x)^2 - (2*p.E z)*z x + (p.E z)^2 := by ring
  simp only [h,E_add,E_const,E_sub,E_mul,variance]
  ring

theorem variance_nonneg (p : Law X) (z : X → ℝ) : 0 ≤ variance p z := by
  rw [variance_centered]
  exact (p.E_const 0).symm.le.trans (p.E_mono fun x _ => sq_nonneg _)

theorem zero_variance {p : Law X} {z : X → ℝ} (hv : variance p z = 0)
    {x : X} (hx : 0 < p.mass x) : z x = p.E z := by
  rw [variance_centered] at hv
  by_contra h
  exact (p.E_pos (f := fun y => (z y - p.E z)^2)
    (fun _ => sq_nonneg _) hx (sq_pos_of_ne_zero (sub_ne_zero.mpr h))).ne' hv

theorem second_nonneg {f g : ℝ → ℝ} {d : ℝ}
    (hmin : IsLocalMin f 0) (h₁ : ∀ t, HasDerivAt f (g t) t) (h₂ : HasDerivAt g d 0) :
    0 ≤ d := by
  have he : deriv f = g := funext fun t => (h₁ t).deriv
  have hd : deriv (deriv f) 0 = d := by rw [he,h₂.deriv]
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg (hd.trans_lt hn) hmin.deriv_eq_zero
    (h₁ 0).continuousAt
  have hc : f =ᶠ[𝓝 0] fun _ => f 0 :=
    (hmin.and hmax).mono fun _ h => le_antisymm h.2 h.1
  have hz := hc.deriv.deriv_eq
  rw [hd,deriv_const',deriv_const'] at hz
  exact hn.ne hz

theorem E_deriv (p : Law X) {f : X → ℝ → ℝ} {f' : X → ℝ} {t : ℝ}
    (hf : ∀ x, HasDerivAt (f x) (f' x) t) :
    HasDerivAt (fun y => p.E (fun x => f x y)) (p.E f') t := by
  unfold E
  exact HasDerivAt.fun_sum fun i _ => (hf i).const_mul (p.mass i)

def dMgf (p : Law X) (z : X → ℝ) (t : ℝ) :=
  p.E (fun x => Real.exp (t*z x) * z x)

def dLog (p : Law X) (z : X → ℝ) (t : ℝ) := dMgf p z t / mgf p z t

theorem mgf_deriv (p : Law X) (z : X → ℝ) (t : ℝ) :
    HasDerivAt (mgf p z) (dMgf p z t) t := by
  refine E_deriv p (f := fun x u => Real.exp (u * z x))
    (f' := fun x => Real.exp (t*z x) * z x) ?_
  intro x
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (z x)).exp

theorem log_deriv (p : Law X) (z : X → ℝ) (t : ℝ) :
    HasDerivAt (fun u => Real.log (mgf p z u)) (dLog p z t) t :=
  (mgf_deriv _ _ _).log (mgf_pos _ _ _).ne'

theorem log_second (p : Law X) (z : X → ℝ) : HasDerivAt (dLog p z) (variance p z) 0 := by
  have h : HasDerivAt (dMgf p z) (p.E (fun x => (z x)^2)) 0 := by
    refine E_deriv p (f := fun x u => Real.exp (u*z x) * z x)
      (f' := fun x => (z x)^2) ?_
    intro x
    simpa only [one_mul,zero_mul,Real.exp_zero,sq] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (z x)).exp.mul_const (z x))
  refine (h.fun_div (mgf_deriv p z 0) (mgf_pos p z 0).ne').congr_deriv ?_
  simp only [variance,mgf_zero,dMgf,zero_mul,Real.exp_zero,one_mul,mul_one,
    div_one,sq]

namespace System
variable (s : System C X)

def condMean (r : Rows C X) (z : X → ℝ) := fun c => (r c).E z

def between (r : Rows C X) (z : X → ℝ) := variance s.w (condMean r z)

theorem decompose (r : Rows C X) (z : X → ℝ) :
    variance (s.marginal r) z =
      s.between r z + s.w.E (fun c => variance (r c) z) := by
  unfold between condMean
  simp only [variance,marginal,E_mix,E_sub]
  ring

variable [DecidableEq X]

/-- Within-record variation is at most ε times the total. -/
theorem within_bound {θ : ℝ} (hθ : θ < 1) {r : Rows C X} (hr : s.Optimal θ r) (z : X → ℝ) :
    s.w.E (fun c => variance (r c) z) ≤ (1-θ) * variance (s.marginal r) z := by
  let e := 1-θ
  let p := s.marginal r
  let f := fun t => Real.log (mgf p z (e*t)) -
    e * s.w.E (fun c => Real.log (mgf (r c) z t))
  let g := fun t => dLog p z (e*t) * e - e * s.w.E (fun c => dLog (r c) z t)
  have hmin : IsLocalMin f 0 := by
    refine Eventually.of_forall fun t => ?_
    change f 0 ≤ f t
    have h0 : f 0 = 0 := by simp [f,E_const]
    rw [h0]
    exact sub_nonneg.mpr (s.log_mgf_test hθ hr z t)
  have hlin (t) : HasDerivAt (fun u => e*u) e t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul e
  have h₁ (t) : HasDerivAt f (g t) t := by
    have ha := (log_deriv p z (e*t)).comp t (hlin t)
    have hb := E_deriv s.w (f := fun c u => Real.log (mgf (r c) z u))
      (f' := fun c => dLog (r c) z t) (fun c => log_deriv _ _ _)
    exact ha.fun_sub (hb.const_mul e)
  have h₂ : HasDerivAt g (variance p z * e * e - e * s.w.E (fun c => variance (r c) z)) 0 := by
    have hc : HasDerivAt (dLog p z) (variance p z) (e*0) := by
      rw [mul_zero]
      exact log_second _ _
    have ha := (hc.comp 0 (hlin 0)).mul_const e
    have hb := E_deriv s.w (f := fun c => dLog (r c) z)
      (f' := fun c => variance (r c) z) (fun c => log_second _ _)
    exact ha.fun_sub (hb.const_mul e)
  have h := sub_nonneg.mp (second_nonneg hmin h₁ h₂)
  apply (mul_le_mul_iff_right₀ (show 0 < e from sub_pos.mpr hθ)).mp
  change _ ≤ e * (e * variance p z)
  exact h.trans (le_of_eq (by ring))

/-- Equation (2) for every minimizer, every real reading and every θ < 1. -/
theorem spectral {θ : ℝ} (hθ : θ < 1) {r : Rows C X} (hr : s.Optimal θ r) (z : X → ℝ) :
    θ * variance (s.marginal r) z ≤ variance s.w (condMean r z) := by
  change _ ≤ s.between r z
  linarith only [s.decompose r z,s.within_bound hθ hr z]

end System
end SoftPrice
