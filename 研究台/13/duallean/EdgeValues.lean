/-
SPDX-License-Identifier: Apache-2.0
The endpoints and exact dual formula, including the case where the dual
slope only tends to infinity.
-/
import ClockTangent

open Finset Filter MeasureTheory RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n] (p : Law (Fin n))

theorem lower_clock (z : Fin n → ℝ) (s : ℝ) :
    p.E z + p.H ≤ ceiling z s := by
  have he : (∫ ω, p.E (G ω) ∂clock n) = 0 := by
    unfold E
    rw [integral_finsetSum _ (fun i _ => (G_int i).const_mul (p.mass i))]
    simp only [integral_const_mul,G_zero,mul_zero,sum_const_zero]
  have hi : Integrable (fun ω => p.E (G ω)) (clock n) :=
    integrable_finsetSum _ fun i _ => (G_int i).const_mul _
  have hg := integral_mono (reward_integrable z s p) (psi_integrable z s)
    (fun ω => reward_le z s p ω)
  unfold reward at hg
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,he,mul_zero,add_zero] at hg
  exact hg

def logP (i : Fin n) := Real.log (p.mass i)

omit [NeZero n] in
theorem psi_log (hp : ∀ i, 0 < p.mass i) : psi (logP p) = 0 := by
  simp only [psi,logP,Real.exp_log (hp _),p.total,Real.log_one]

omit [NeZero n] in
theorem logP_mean : p.E (logP p) = -p.H := (neg_neg _).symm

theorem small_slope (hp : ∀ i, 0 < p.mass i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ ceiling (logP p) s < s*δ := by
  have ht := (stationary_origin (logP p)).tendsto_slope_zero_right
  obtain ⟨s,h,hs⟩ := ((ht.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  have hs' : 0 < s := hs
  refine ⟨s,hs',?_⟩
  simpa only [zero_add,ceiling_zero,psi_log p hp,sub_zero,smul_eq_mul,inv_mul_lt_iff₀ hs']
    using h

theorem frontier_nonneg {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) : 0 ≤ frontier p d := by
  obtain ⟨y,hy,h₀⟩ := costs_positive p hd hu
  exact h₀.trans (le_csSup (costs_bounded _ _) hy)

theorem frontier_cap (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    frontier p d ≤ p.H := by
  simpa only [ceiling_zero,psi_log p hp,logP_mean,zero_sub,neg_neg,zero_mul,sub_zero]
    using frontier_le p hd hu (logP p) 0

theorem frontier_lt (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 < d) (hu : d ≤ p.H) :
    frontier p d < p.H := by
  obtain ⟨s,hs,he⟩ := small_slope p hp hd
  have h := frontier_le p hd.le hu (logP p) s
  rw [logP_mean] at h
  linarith only [h,he]

theorem dual_at_H (hp : ∀ i, 0 < p.mass i) : IsGLB (dualValues p p.H) 0 := by
  constructor
  · rintro _ ⟨z,s,_,rfl⟩
    exact (frontier_nonneg p p.H_nonneg le_rfl).trans (frontier_le p p.H_nonneg le_rfl z s)
  intro b hb
  by_contra! hpos
  obtain ⟨s,hs,he⟩ := small_slope p hp hpos
  let z := fun i => logP p i / s
  have hz : s * p.E z = -p.H := by
    rw [← logP_mean,← E_mul]
    exact p.E_congr fun i => mul_div_cancel₀ _ hs.ne'
  have hl : b ≤ ceiling z s⁻¹ - p.E z - s⁻¹*p.H := hb ⟨z,s⁻¹,(inv_pos.mpr hs).le,rfl⟩
  have h := mul_le_mul_of_nonneg_left hl hs.le
  rw [mul_sub,mul_sub,← mul_assoc s s⁻¹,mul_inv_cancel₀ hs.ne',one_mul,hz] at h
  rw [reciprocal _ hs] at he
  change s * ceiling z s⁻¹ < _ at he
  linarith only [h,he]

theorem frontier_H (hp : ∀ i, 0 < p.mass i) : frontier p p.H = 0 := by
  refine le_antisymm ((dual_at_H p hp).2 ?_) (frontier_nonneg p p.H_nonneg le_rfl)
  rintro _ ⟨z,s,_,rfl⟩
  exact frontier_le p p.H_nonneg le_rfl z s

theorem frontier_zero (hp : ∀ i, 0 < p.mass i) : frontier p 0 = p.H := by
  refine le_antisymm (frontier_cap p hp le_rfl p.H_nonneg) ?_
  rcases p.H_nonneg.eq_or_lt with hz|h
  · exact (frontier_nonneg p le_rfl p.H_nonneg).trans' hz.ge
  obtain ⟨z,s,_,he⟩ := supporting_value p hp le_rfl h
  linarith only [he,lower_clock p z s]

theorem dual_all (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    IsGLB (dualValues p d) (frontier p d) := by
  rcases hu.eq_or_lt with rfl|h
  · rw [frontier_H p hp]
    exact dual_at_H p hp
  · exact (fixed_frontier p hp hd h).2.1.isGLB

theorem interior_contact (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 < d) (hu : d < p.H) :
    ∃ z s, 0 < s ∧ ceiling z s - p.E z - s*d = frontier p d := by
  obtain ⟨z,s,hs,he⟩ := supporting_value p hp hd.le hu
  refine ⟨z,s,lt_of_le_of_ne hs ?_,he⟩
  rintro rfl
  have hl := lower_clock p z 0
  linarith only [he,hl,frontier_lt p hp hd hu.le]

theorem reverse_upper {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) (z : Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) : p.E z + d + s * frontier p d ≤ ceiling z s := by
  rw [reciprocal _ hs]
  have h := mul_le_mul_of_nonneg_left (frontier_le p hd hu (fun i => z i/s) s⁻¹) hs.le
  have he : s * p.E (fun i => z i / s) = p.E z := by
    rw [← E_mul]
    exact p.E_congr fun i => mul_div_cancel₀ _ hs.ne'
  rw [mul_sub,mul_sub,he,← mul_assoc s s⁻¹,mul_inv_cancel₀ hs.ne',one_mul] at h
  linarith only [h]

theorem frontier_involution (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    frontier p (frontier p d) = d := by
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [frontier_zero p hp,frontier_H p hp]
  rcases hu.eq_or_lt with rfl|hu'
  · rw [frontier_H p hp,frontier_zero p hp]
  have hb := frontier_nonneg p hd hu
  have hlt := frontier_lt p hp h hu
  obtain ⟨z,s,hs,he⟩ := interior_contact p hp h hu'
  have hrev := reverse_upper p hb hlt.le z hs
  refine le_antisymm ((mul_le_mul_iff_right₀ hs).mp ?_) ?_
  · linarith only [he,hrev]
  obtain ⟨y,r,hr,hyr⟩ := supporting_value p hp hb hlt
  rcases hr.eq_or_lt with rfl|hr'
  · linarith only [lower_clock p y 0,hyr,hu]
  · linarith only [reverse_upper p hd hu y hr',hyr]

theorem frontier_strict (hp : ∀ i, 0 < p.mass i) :
    StrictAntiOn (frontier p) (Set.Icc 0 p.H) := by
  rintro a ⟨ha,_⟩ b ⟨hb,hb'⟩ hab
  rcases ha.eq_or_lt with rfl|ha'
  · rw [frontier_zero p hp]
    exact frontier_lt p hp hab hb'
  obtain ⟨z,s,hs,he⟩ := interior_contact p hp ha' (hab.trans_le hb')
  linarith only [frontier_le p hb hb' z s,he,mul_lt_mul_of_pos_left hab hs]

end DualClock
