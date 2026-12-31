/-
SPDX-License-Identifier: Apache-2.0
Independence of the actual incidence columns, not just of rescaled columns.
-/
import Spectral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice.System

variable {C X : Type} [Fintype C] [Fintype X] [DecidableEq X] (s : System C X)

abbrev Active (r : Rows C X) := {x : X // 0 < (s.marginal r).mass x}

def column (x : X) (c : C) : ℝ := if x ∈ s.menu c then 1 else 0

theorem kernel_zero {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {r : Rows C X}
    (hr : s.Optimal θ r) (z : X → ℝ) (hz : ∀ c, (r c).E z = 0)
    (x : s.Active r) : z x.val = 0 := by
  have h : variance s.w (condMean r z) = 0 := by
    unfold condMean
    simp only [variance,hz,E_const,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sub_self]
  have he : (s.marginal r).E z = 0 := by simp only [marginal,E_mix,hz,E_const]
  have hle := s.spectral h₁ hr z
  rw [h] at hle
  have hv : variance (s.marginal r) z = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle h₀) (variance_nonneg _ _)
  exact (zero_variance hv x.property).trans he

/-- In particular no two used labels can have the same incidence column. -/
theorem active_columns {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {r : Rows C X}
    (hr : s.Optimal θ r) :
    LinearIndependent ℝ (fun x : s.Active r => s.column x.val) := by
  let p := s.marginal r
  let β := (1-θ)⁻¹
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let z := fun x => if h : 0 < p.mass x then a ⟨x,h⟩ / p.mass x ^ β else 0
  have hm (c) : (r c).E z = 0 := by
    let d := powerSum (1-θ) p (s.menu c)
    have hd : 0 < d := powerSum_pos _ (s.covers_marginal hr.1 c)
    have hs := congrFun ha c
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hs
    have he : (r c).E z * d = ∑ i : s.Active r, a i * s.column i.val c := by
      rw [E,sum_mul,← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < p.mass x)
        (fun x => (r c).mass x * z x * d)]
      have hout (x : {x // ¬ 0 < p.mass x}) : z x.val = 0 := dite_eq_right x.property
      simp only [hout,mul_zero,zero_mul,sum_const_zero,add_zero]
      refine sum_congr rfl fun i _ => ?_
      have hrow := congrFun (s.every_power h₁ hr) c
      have hz : z i.val = a i / p.mass i.val ^ β := dite_eq_left i.property
      have hp : 0 < p.mass i.val ^ β := Real.rpow_pos_of_pos i.property _
      rw [hz,hrow]
      change (if i.val ∈ s.menu c then p.mass i.val ^ β / d else 0) *
        (a i / p.mass i.val ^ β) * d = a i * (if i.val ∈ s.menu c then 1 else 0)
      split
      · field_simp
      · ring
    exact (mul_eq_zero.mp (he.trans hs)).resolve_right hd.ne'
  intro i
  have hz := s.kernel_zero h₀ h₁ hr z hm i
  rw [show z i.val = a i / p.mass i.val ^ β from dite_eq_left i.property] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (Real.rpow_pos_of_pos i.property β).ne'

theorem support_bound {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {r : Rows C X}
    (hr : s.Optimal θ r) : Fintype.card (s.Active r) ≤ Fintype.card C := by
  simpa only [Module.finrank_pi] using (s.active_columns h₀ h₁ hr).fintype_card_le_finrank

end SoftPrice.System
