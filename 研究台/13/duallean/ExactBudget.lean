/-
SPDX-License-Identifier: Apache-2.0
A finite record refinement fixes an exact target d while preserving p and the
dual earnings. The finite achievable upper-test region is symmetric before closure.
-/
import Swap

open Finset RankRead RankRead.Law SoftPrice
noncomputable section
namespace RankRead.Model
open DualClock

variable {C : Type} [Fintype C] {n : ℕ} (m : Model C n)

def refinedLaw (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : Law (C × Option (Fin n)) where
  mass y := m.w.mass y.1 * (match y.2 with
    | none => a
    | some i => (1-a) * (m.row y.1).mass i)
  nonneg y := by
    refine mul_nonneg (m.w.nonneg _) ?_
    cases y.2 with
    | none => exact ha
    | some i => exact mul_nonneg (sub_nonneg.mpr ha') ((m.row _).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type,Fintype.sum_option,← mul_sum,total,mul_one]
    simp only [add_sub_cancel,mul_one,total]

def refined (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :=
  channel (m.refinedLaw a ha ha') (fun y => match y.2 with
    | none => m.row y.1
    | some x => sure x)

variable {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)

theorem refinement_E (g : C × Option (Fin n) → ℝ) :
    (m.refined a ha ha').w.E g =
      m.w.E (fun c => a*g (c,none) + (1-a)*(m.row c).E (fun x => g (c,some x))) := by
  simp only [refined,channel,refinedLaw,E,Fintype.sum_prod_type,Fintype.sum_option,
    mul_assoc,← mul_sum,mul_add]

theorem refine_project (g : C → ℝ) :
    (m.refined a ha ha').w.E (fun y => g y.1) = m.w.E g := by
  rw [refinement_E]
  refine m.w.E_congr fun c => ?_
  simp only [E_const]
  ring

theorem refine_keep (g : C → Fin n → ℝ) :
    (m.refined a ha ha').earned (fun y => g y.1) = m.earned g := by
  rw [earned,refinement_E,earned]
  refine m.w.E_congr fun c => ?_
  simp only [refined,channel,sure_E]
  ring

theorem refine_marginal : (m.refined a ha ha').marginal = m.marginal := by
  refine by_E fun g => ?_
  rw [marginal,marginal,E_mix,E_mix]
  exact m.refine_keep ha ha' (fun _ => g)

theorem refine_noise : (m.refined a ha ha').noise = a*m.noise := by
  rw [noise,refinement_E,noise,← E_mul]
  refine m.w.E_congr fun c => ?_
  simp only [refined,channel,sure_H,E_const,mul_zero,add_zero]

theorem refine_test {Y : Scores C n} (hY : Test m.w Y) :
    Test (m.refined a ha ha').w (fun y => Y y.1) := by
  intro q
  exact (m.refine_project ha ha' (fun c => best q (Y c))).le.trans (hY q)

def fraction (v : ℝ) := v/m.noise

theorem noise_nonneg : 0 ≤ m.noise :=
  (m.w.E_const 0).symm.le.trans (m.w.E_mono fun c _ => (m.row c).H_nonneg)

theorem fraction_spec {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ m.noise) :
    0 ≤ m.fraction v ∧ m.fraction v ≤ 1 ∧ m.fraction v * m.noise = v := by
  unfold fraction
  rcases m.noise_nonneg.eq_or_lt with hz|hp
  · have he := le_antisymm (hu.trans hz.ge) hv
    simp [← hz,he]
  exact ⟨div_nonneg hv hp.le,(div_le_iff₀ hp).mpr (by rwa [one_mul]),
    div_mul_cancel₀ _ hp.ne'⟩

variable [DecidableEq C]

theorem positive_version {Y : Scores C n} (hy : Test m.w Y) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (q : Model D n),
      q.positive ∧ q.marginal = m.marginal ∧ q.noise = m.noise ∧ m.earned Y ≤ q.Hstar :=
  ⟨m.Active,inferInstance,inferInstance,m.positivePart,fun i => i.property,m.active_marginal,
    m.active_noise,(m.active_earned Y).ge.trans (m.positivePart.score_lower (m.active_valid hy))⟩

/-- For any valid score and any smaller target noise, a finite positive model
has precisely that noise, the exact old marginal and at least the old score. -/
theorem refine_certificate {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ m.noise)
    {Y : Scores C n} (hy : Test m.w Y) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (q : Model D n),
      q.positive ∧ q.marginal = m.marginal ∧ q.noise = v ∧ m.earned Y ≤ q.Hstar := by
  obtain ⟨h₀,h₁,he⟩ := m.fraction_spec hv hu
  let z := m.refined _ h₀ h₁
  have h : Test z.w (fun y => Y y.1) := m.refine_test h₀ h₁ hy
  obtain ⟨D,hD,hD',q,hq,hp,hd,hb⟩ := z.positive_version h
  exact ⟨D,hD,hD',q,hq,hp.trans (m.refine_marginal h₀ h₁),
    hd.trans ((m.refine_noise h₀ h₁).trans he),(m.refine_keep h₀ h₁ Y).ge.trans hb⟩

end RankRead.Model

namespace DualClock
variable {n : ℕ}

/-- A finite model at exact row entropy d certifies a lower bound b on H*. -/
def Achieves (p : Law (Fin n)) (d b : ℝ) :=
  ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
    m.positive ∧ m.marginal = p ∧ m.noise = d ∧ b ≤ m.Hstar

theorem exchange {p : Law (Fin n)} {d b : ℝ} (hb : 0 ≤ b) (h : Achieves p d b) :
    Achieves p b d := by
  obtain ⟨C,_,_,m,_,rfl,rfl,hb'⟩ := h
  let P := assignment m.row
  let z := m.transposeChannel P.law id
  obtain ⟨he,hd,_⟩ := m.transpose_values m.canonical_saturated
  obtain ⟨D,hD,hD',q,hq,hp,hv,hl⟩ := z.refine_certificate hb (hb'.trans hd) P.test
  have he' : z.earned P.score = m.noise := m.saturation_identity m.canonical_saturated
  exact ⟨D,hD,hD',q,hq,hp.trans he,hv,he'.ge.trans hl⟩

/-- Symmetry at a fixed prescribed marginal is exact even for finite certificates,
not merely at the level of suprema. -/
theorem exact_reciprocity (p : Law (Fin n)) {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) :
    Achieves p d b ↔ Achieves p b d := ⟨exchange hb,exchange hd⟩

end DualClock
