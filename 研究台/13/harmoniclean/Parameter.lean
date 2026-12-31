/-
SPDX-License-Identifier: Apache-2.0
The positive-budget Gibbs slope exists and is unique. This proof uses
continuity and strict logarithmic comparison, not differentiation of series.
-/
import CountableGibbs

open Finset Filter
open scoped Topology
noncomputable section
namespace HarmonicMenu

def moment (l : ℝ) := ∑' i, term l i * h i
def mean (l : ℝ) := (Z l)⁻¹ * moment l

theorem moment_summable {l : ℝ} (hl : 1 < l) : Summable (fun i => term l i * h i) := by
  let d := (l-1)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hl)
  have he : 1 < l-d := by unfold d; linarith
  refine ((summable_term he).mul_left (1/d)).of_nonneg_of_le
    (fun i => mul_nonneg (term_pos _ _).le (h_nonneg i)) ?_
  intro i
  have h1 : d*h i ≤ Real.exp (d*h i) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [one_div, le_inv_mul_iff₀ hd, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h1 (term_pos l i).le).trans (le_of_eq ?_)
  rw [term,term,← Real.exp_add]
  congr 1
  ring

theorem mean_sum {l : ℝ} (hl : 1 < l) : HasSum (fun i => W l i * h i) (mean l) := by
  simp only [W,mean,mul_assoc]
  exact (moment_summable hl).hasSum.mul_left _

theorem W_entropy {l : ℝ} (hl : 1 < l) :
    entropy (W l) = l * mean l + Real.log (Z l) :=
  (countable_gibbs (fun i => (W_pos hl i).le) (W_sum hl) (mean_sum hl) hl).2.2.2.mpr rfl

theorem mean_continuous {a b : ℝ} (ha : 1 < a) : ContinuousOn mean (Set.Icc a b) := by
  have hz : ContinuousOn Z (Set.Icc a b) :=
    continuousOn_tsum (f := fun i l => term l i)
      (fun _ => (continuous_id.neg.mul continuous_const).rexp.continuousOn)
      (summable_term ha) (fun i l hl => by
        rw [Real.norm_eq_abs,abs_of_pos (term_pos _ _)]
        exact term_anti hl.1 _)
  have hm : ContinuousOn moment (Set.Icc a b) :=
    continuousOn_tsum (f := fun i l => term l i * h i)
      (fun _ => ((continuous_id.neg.mul continuous_const).rexp.mul continuous_const).continuousOn)
      (moment_summable ha) (fun i l hl => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (term_pos _ _).le (h_nonneg _))]
        exact mul_le_mul_of_nonneg_right (term_anti hl.1 _) (h_nonneg _))
  exact (hz.inv₀ (fun _ hl => (Z_pos (ha.trans_le hl.1)).ne')).mul hm

theorem W_injective {l r : ℝ} (hl : 1 < l) (hr : 1 < r) (he : W l = W r) : l = r := by
  have hh (i) : -l * h i - Real.log (Z l) = -r * h i - Real.log (Z r) := by
    rw [← log_W hl, ← log_W hr, he]
  have h₀ := hh 0
  have h₁ := hh 1
  rw [h_zero] at h₀
  have h1 : h 1 = 1 := by rw [h_step 0,h_zero]; norm_num
  rw [h1] at h₁
  linarith only [h₀,h₁]

theorem mean_strictAnti : StrictAntiOn mean (Set.Ioi 1) := by
  intro a ha b hb hab
  have ha' := Set.mem_Ioi.mp ha
  have hb' := Set.mem_Ioi.mp hb
  have h1 := (countable_gibbs (fun i => (W_pos ha' i).le) (W_sum ha')
    (mean_sum ha') hb').2.2
  have h2 := (countable_gibbs (fun i => (W_pos hb' i).le) (W_sum hb')
    (mean_sum hb') ha').2.2.1
  have h3 := lt_of_le_of_ne h1.1 (fun he => hab.ne (W_injective ha' hb' (h1.2.mp he)))
  rw [W_entropy ha'] at h3
  rw [W_entropy hb'] at h2
  by_contra! hle
  linarith only [h3,h2,mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hle)]

theorem mean_large (t : ℝ) : ∃ l, 1 < l ∧ l < 2 ∧ t < mean l := by
  obtain ⟨d,hd,hd'⟩ := ((h_top.eventually (eventually_gt_atTop t)).and
    (h_top.eventually (eventually_gt_atTop 0))).exists
  obtain ⟨k,hk⟩ := slow_large le_rfl (d * h d / (h d - t))
  have hv : ∀ᶠ l in 𝓝 (1 : ℝ), d * h d / (h d - t) < part (k+1) l :=
    (part_continuous _).continuousAt.eventually (lt_mem_nhds hk)
  have hv' := (hv.and (gt_mem_nhds (one_lt_two : (1:ℝ)<2))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  obtain ⟨l,⟨hl,hl'⟩,hleft⟩ := (hv'.and self_mem_nhdsWithin).exists
  have h1 : 1 < l := hleft
  have hb : d*h d < Z l * (h d - t) :=
    (div_lt_iff₀ (sub_pos.mpr hd)).mp (hl.trans_le (part_le_Z _ h1))
  have hm : Z l * h d ≤ moment l + d * h d := by
    let r := fun i : ℕ => if i < d then h d else 0
    have hs : HasSum r (d * h d) := by
      have he : HasSum r (∑ i ∈ range d, r i) := hasSum_sum_of_ne_finset_zero (s := range d) (f := r)
        (fun i hi => ite_eq_right (mt mem_range.mpr hi))
      have ht : ∑ i ∈ range d, r i = d * h d := by
        rw [sum_congr rfl (g := fun _ => h d) (fun i hi => ite_eq_left (mem_range.mp hi)),
          sum_const,card_range,nsmul_eq_mul]
      rwa [ht] at he
    have hu := (moment_summable h1).hasSum.add hs
    have hv := (summable_term h1).hasSum.mul_right (h d)
    have hcomp (i : ℕ) : term l i * h d ≤ term l i * h i + r i := by
      by_cases hi : i < d
      · rw [show r i = h d from ite_eq_left hi]
        have he : term l i ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans h1.le)) (h_nonneg _))
        exact (mul_le_of_le_one_left hd'.le he).trans
          (le_add_of_nonneg_left (mul_nonneg (term_pos _ _).le (h_nonneg _)))
      rw [show r i = 0 from ite_eq_right hi,add_zero]
      exact mul_le_mul_of_nonneg_left (h_strict.monotone (not_lt.mp hi)) (term_pos _ _).le
    exact hv.tsum_eq.ge.trans ((hv.summable.tsum_le_tsum hcomp hu.summable).trans hu.tsum_eq.le)
  refine ⟨l,h1,hl',?_⟩
  rw [mean, lt_inv_mul_iff₀ (Z_pos h1)]
  linarith only [hb,hm]

theorem mean_small {t : ℝ} (ht : 0 < t) : ∃ l, 2 < l ∧ mean l < t := by
  let l := 3 + Real.log (Z 2) / t
  have hZ := Real.log_nonneg (Z_one (l := 2) one_lt_two)
  have h2 : 2 < l := by unfold l; linarith only [div_nonneg hZ ht.le]
  have hl := one_lt_two.trans h2
  have h := (countable_gibbs (fun i => (W_pos hl i).le) (W_sum hl)
    (mean_sum hl) one_lt_two).2.2.1
  rw [W_entropy hl] at h
  have he : Real.log (Z 2) < (l - 2)*t := by
    unfold l
    rw [sub_mul,add_mul,div_mul_cancel₀ _ ht.ne']
    linarith only [ht]
  refine ⟨l,h2,(mul_lt_mul_iff_right₀ (sub_pos.mpr h2)).mp ?_⟩
  linarith only [h,he,Real.log_nonneg (Z_one hl)]

/-- Equation (2), with the original infinite series and natural log units. -/
theorem unique_parameter {t : ℝ} (ht : 0 < t) :
    ∃! l, 1 < l ∧ HasSum (fun i => W l i * h i) t := by
  obtain ⟨a,ha,ha',hat⟩ := mean_large t
  obtain ⟨b,hb,hbt⟩ := mean_small ht
  obtain ⟨l,hl,he⟩ := intermediate_value_Icc' (ha'.trans hb).le (mean_continuous ha)
    (show t ∈ Set.Icc (mean b) (mean a) from ⟨hbt.le,hat.le⟩)
  have h1 := ha.trans_le hl.1
  refine ⟨l,⟨h1,he ▸ mean_sum h1⟩,?_⟩
  rintro r ⟨hr,hrt⟩
  exact mean_strictAnti.injOn hr h1 (((mean_sum hr).unique hrt).trans he.symm)

theorem optimized_entropy {l : ℝ} (hl : 1 < l) :
    envelope (mean l) = entropy (W l) := by
  have ht := (mean_sum hl).nonneg (fun i => mul_nonneg (W_pos hl i).le (h_nonneg _))
  exact le_antisymm ((envelope_le ht hl).trans (W_entropy hl).ge)
    (lower_envelope (fun r hr =>
      (countable_gibbs (fun i => (W_pos hl i).le) (W_sum hl) (mean_sum hl) hr).2.2.1))

end HarmonicMenu
