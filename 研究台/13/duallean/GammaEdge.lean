/-
SPDX-License-Identifier: Apache-2.0
The unrestricted conjugate: strict convexity from Gamma recurrence, both
boundary limits and the unique positive-information optimizing slope.
-/
import ClockLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
open Filter

open scoped Topology
noncomputable section
namespace DualClock

theorem Λinf_zero : Λinf 0 = 0 := by simp [Λinf]

theorem Λinf_diff {s : ℝ} (hs : s < 1) : DifferentiableAt ℝ Λinf s := by
  have h := (Real.hasDerivAt_Gamma_of_pos (sub_pos.mpr hs)).differentiableAt
  exact ((h.comp s (differentiableAt_const _ |>.sub differentiableAt_id)).log
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne').sub (differentiableAt_id.mul_const _)

theorem Λinf_stationary : HasDerivAt Λinf 0 0 := by
  have h : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 := by
    simpa using Real.hasDerivAt_Gamma_nat 0
  have hg := h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_sub 1) (by simp)
  have ht := (hg.log (by simp)).fun_sub ((hasDerivAt_id' (0:ℝ)).mul_const Real.eulerMascheroniConstant)
  simpa only [Function.comp_def,sub_zero,Real.Gamma_one,one_mul,mul_one,div_one,neg_mul_neg,sub_self]
    using! ht

theorem recurrence {s : ℝ} (hs : s < 1) :
    Λinf s = Real.log (Real.Gamma (1-s+1)) - Real.log (1-s) - s * Real.eulerMascheroniConstant := by
  rw [Λinf,Real.Gamma_add_one (sub_pos.mpr hs).ne',Real.log_mul (sub_pos.mpr hs).ne'
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne']
  ring

theorem Λinf_strict : StrictConvexOn ℝ (Set.Iio 1) Λinf := by
  refine ⟨convex_Iio _,?_⟩
  intro x hx y hy hne a b ha hb hab
  have hx' := sub_pos.mpr (Set.mem_Iio.mp hx)
  have hy' := sub_pos.mpr (Set.mem_Iio.mp hy)
  have hxy : a*x+b*y < 1 := by
    linarith only [mul_pos ha hx',mul_pos hb hy',hab]
  have hl := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hx') (Set.mem_Ioi.mpr hy')
    (by intro he; exact hne (by linarith only [he])) ha hb hab
  have hu := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (add_pos hx' one_pos))
    (Set.mem_Ioi.mpr (add_pos hy' one_pos)) ha.le hb.le hab
  simp only [Function.comp_apply,smul_eq_mul] at hu hl ⊢
  rw [show a*(1-x)+b*(1-y) = 1-(a*x+b*y) by linarith only [hab]] at hl
  rw [show a*(1-x+1)+b*(1-y+1) = 1-(a*x+b*y)+1 by linarith only [hab]] at hu
  rw [recurrence hxy,recurrence hx,recurrence hy]
  linarith only [hl,hu]

theorem Λinf_large : Tendsto Λinf (𝓝[<] 1) atTop := by
  have ht : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < 1-x
      exact sub_pos.mpr (Set.mem_Iio.mp hx)
  have hlow := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  have harg : Tendsto (fun x : ℝ => 1-x+1) (𝓝[<] 1) (𝓝 1) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).add_const (1:ℝ)
  have hc := (Real.hasDerivAt_Gamma_of_pos one_pos).continuousAt.tendsto.comp harg
  have hl := ((Real.continuousAt_log (show Real.Gamma 1 ≠ 0 by simp)).tendsto.comp hc)
  have he : Tendsto (fun x : ℝ => -(x*Real.eulerMascheroniConstant)) (𝓝[<] 1)
      (𝓝 (-(1 * Real.eulerMascheroniConstant))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).neg
  refine ((hl.add_atTop hlow).atTop_add he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [recurrence hx]
  simp only [Function.comp_apply,sub_eq_add_neg]

theorem Λ_nonneg (n : ℕ) [NeZero n] (s : ℝ) : 0 ≤ Λ n s := by
  have h := lower_clock (uniformLaw n) 0 s
  rw [uniform_entropy,show (uniformLaw n).E 0 = 0 by simp [RankRead.Law.E],zero_add] at h
  exact sub_nonneg.mpr h

theorem Λinf_pos {s : ℝ} (hs : 0 < s) (h1 : s < 1) : 0 < Λinf s :=
  (Λ_nonneg 1 s).trans_lt (strict_Jensen 1 hs h1)

def ratio (t s : ℝ) := (t + Λinf s) / s
def candidates (t : ℝ) := ratio t '' Set.Ioo 0 1
def boundary (t : ℝ) := sInf (candidates t)
def J (v : ℝ) := sSup {u | ∃ s ∈ Set.Ico (0:ℝ) 1, s*v - Λinf s = u}

theorem candidates_ne (t : ℝ) : (candidates t).Nonempty :=
  ⟨_, 1/2, ⟨by norm_num,by norm_num⟩,rfl⟩

theorem ratio_pos {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 < ratio t s := div_pos (add_pos_of_nonneg_of_pos ht (Λinf_pos hs.1 hs.2)) hs.1

theorem candidate_lower {t : ℝ} (ht : 0 ≤ t) :
    0 ∈ lowerBounds (candidates t) := by
  rintro _ ⟨s,hs,rfl⟩
  exact (ratio_pos ht hs).le

theorem boundary_le {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    boundary t ≤ ratio t s := csInf_le ⟨_,candidate_lower ht⟩ ⟨s,⟨hs,h1⟩,rfl⟩

theorem boundary_zero : boundary 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add ?_)
    (le_csInf (candidates_ne _) (candidate_lower le_rfl))
  intro ε hε
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨s,⟨h₀,h₁⟩,hs⟩ := ((he.and h1).and
    (Λinf_stationary.tendsto_slope_zero_right.eventually (gt_mem_nhds hε))).exists
  refine (boundary_le le_rfl h₀ h₁).trans (le_of_lt ?_)
  simpa only [zero_add,Λinf_zero,sub_zero,smul_eq_mul,ratio,div_eq_inv_mul] using hs

end DualClock
