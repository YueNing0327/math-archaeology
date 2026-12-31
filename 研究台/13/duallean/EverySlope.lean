/-
SPDX-License-Identifier: Apache-2.0
Equations (6)–(7) at every positive slope, not only at a selected budget.
-/
import FixedAlphabet

open Filter Finset RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n] (p : Law (Fin n))

theorem scaled_intercept (hp : ∀ i, 0 < p.mass i) {z y : Fin n → ℝ} {s : ℝ}
    (hs : 0 < s) (hz : centered p s z = Fp p s) (hy : centered p s⁻¹ y = Fp p s⁻¹)
    (hz' : ∑ i, z i = 0) (hy' : ∑ i, y i = 0) : y = fun i => z i / s := by
  have he := center_scale p z hs
  rw [hz,Fp_reciprocal p hp hs] at he
  have h₁ := (mul_left_cancel₀ hs.ne' (add_right_cancel he)).symm
  have h₂ : ∑ i, z i / s = 0 := by simp only [div_eq_mul_inv, ← sum_mul, hz',zero_mul]
  exact normalized_unique hy h₁ hy' h₂

theorem Fp_origin (hp : ∀ i, 0 < p.mass i) :
    Fp p 0 = 0 ∧ HasDerivAt (Fp p) 0 0 := by
  have hz : centered p 0 (logP p) = 0 := by
    rw [centered,ceiling_zero,psi_log _ hp,logP_mean]
    ring
  have he : centered p 0 (logP p) = Fp p 0 := by
    refine le_antisymm ?_ (Fp_le _ _ _)
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    rw [hz,centered]
    linarith only [lower_clock p z 0]
  have hb : tiltMean (logP p) 0 = 0 :=
    (ceiling_deriv (logP p) 0).unique (stationary_origin _)
  exact ⟨he.symm.trans hz,(Fp_derivative p he).congr_deriv hb⟩

theorem Fp_smooth (hp : ∀ i, 0 < p.mass i) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (Fp p) (deriv (Fp p) s) s := by
  obtain ⟨z,hz⟩ := intercept p hp hs
  exact (Fp_derivative p hz).differentiableAt.hasDerivAt

theorem derivative_reciprocal (hp : ∀ i, 0 < p.mass i) {s : ℝ} (hs : 0 < s) :
    s * deriv (Fp p) s - Fp p s = p.H - deriv (Fp p) s⁻¹ := by
  have hi := (hasDerivAt_id' s).inv hs.ne'
  have ha := (Fp_smooth p hp (inv_pos.mpr hs).le).comp s hi
  have hc := ((hasDerivAt_id' s).mul ha).add
    (((hasDerivAt_id' s).sub_const 1).mul_const p.H)
  have he : Fp p =ᶠ[𝓝 s] (fun x => x * Fp p x⁻¹ + (x-1)*p.H) :=
    (eventually_gt_nhds hs).mono fun _ h => Fp_reciprocal p hp h
  have h := (Fp_smooth p hp hs.le).unique (hc.congr_of_eventuallyEq he)
  simp only [Function.comp_apply] at h
  rw [h,Fp_reciprocal p hp hs]
  field_simp
  ring

theorem interior_derivative (hp : ∀ i, 0 < p.mass i) (hH : 0 < p.H)
    {s : ℝ} (hs : 0 < s) : 0 < deriv (Fp p) s ∧ deriv (Fp p) s < p.H := by
  have hz := Fp_origin p hp
  have h₀ := derivative_strict p hp hH (Set.mem_Ici.mpr le_rfl) hs.le hs
  rw [hz.2.deriv] at h₀
  obtain ⟨y,hy⟩ := intercept p hp (inv_pos.mpr hs).le
  have hlt := strict_slope p hp hH hy le_rfl (inv_pos.mpr hs).ne'
  rw [hz.1,← (Fp_derivative p hy).deriv] at hlt
  have h := derivative_reciprocal p hp (inv_pos.mpr hs)
  rw [inv_inv] at h
  exact ⟨h₀,by linarith only [h,hlt]⟩

theorem equation_seven (hp : ∀ i, 0 < p.mass i) (hH : 0 < p.H)
    {s : ℝ} (hs : 0 < s) :
    Jp p (deriv (Fp p) s) = s * deriv (Fp p) s - Fp p s ∧
    Jp p (deriv (Fp p) s) = p.H - deriv (Fp p) s⁻¹ := by
  obtain ⟨hd,hu⟩ := interior_derivative p hp hH hs
  obtain ⟨u,hu',hder,_,h₁,h₂,hunique⟩ := parametric p hp hd hu
  have he := hunique s hs rfl
  rw [← he] at h₁ h₂
  exact ⟨h₁,h₂⟩

end DualClock
