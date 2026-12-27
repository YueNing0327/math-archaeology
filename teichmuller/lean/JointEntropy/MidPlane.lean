import JointEntropy.MidPriceArea
import JointEntropy.MidTallRows
import JointEntropy.MidOverlap
import JointEntropy.MidFirstCorrected
import JointEntropy.MidBudgetWindow

/-! Actual two-dimensional area prices in the tall regime, d = .173. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy

def midPlaneBalance (r p b h h₂ D s : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  let v := fun y => height 0.173 (I y)
  1 - midAreaPrice r U I - h * (1 - midAreaPrice r U (firstRowsAt 0.173 I)) + D*b^2 -
    h₂ * rawT2 b p (volume.restrict U) v + s * (∫ y in U, v y)

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R r p b h h₂ D s z : ℝ}

/-- The first-layer estimate in the 0.173 normalization. In particular, the 9/8 factor
comes from comparison of the two actual corrected transverse entropies. -/
theorem mid_budget_expand
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) (hh : 0 ≤ h) :
    let v := fun y => height 0.173 (I y)
    let l := fun y => volume.real (I y)
    D*b^2 + (∫ y in U, rowTerm 1.377 h s (l y) (v y)) +
      ((1 - 9/8*1.377*h) * correctedEntropyAt 0.173 U I - h₂ * rawT2 b p (volume.restrict U) v)
       ≤ midPlaneBalance r p b h h₂ D s U I := by
  intro v l
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hc := mid_first_corrected hU hS hUs hR hs hI
  have ho := mid_area_original_le hU hS hUs hR hs hI hr
  have hf := mid_area_first_ge hU hS hUs hR hs hI hr
  let original := fun y => psi (l y) -
    l y * positivePrice 1.377 (2*Real.log 2*v y/l y - Real.log (l y)) - 2*Real.log 2*v y
  let first := fun y => cutPsi 1.377 (l y-v y)
  obtain ⟨hi, hj, hk⟩ := mid_row_components (δ := volume.restrict U) hR hs hI
    (by norm_num : (1:ℝ) ≤ 1.377)
  have hv : Integrable v (volume.restrict U) :=
    (mid_row_data (δ := volume.restrict U) hR hs hI (by norm_num : (1:ℝ) ≤ 1.377) h s).2.1
  have hi' : Integrable original (volume.restrict U) :=
    (hi.sub hj).sub (hv.const_mul (2*Real.log 2))
  have hk' : Integrable first (volume.restrict U) := hk
  have heq : (∫ y in U, rowTerm 1.377 h s (l y) (v y)) =
      (∫ y in U, original y) - 1.377*h*(∫ y in U, first y) + s*(∫ y in U, v y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi' (hk'.const_mul _), ← integral_add
        (show Integrable (fun y => original y - 1.377*h*first y) (volume.restrict U) from
          hi'.sub (hk'.const_mul _)) (hv.const_mul _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [original, first, rowTerm]
    ring
  change correctedEntropyAt 0.173 U I + (∫ y in U, original y) ≤ 1 - midAreaPrice r U I at ho
  change 1 - midAreaPrice r U (firstRowsAt 0.173 I) ≤ 1.377 *
    (correctedEntropyAt 0.173 U (firstRowsAt 0.173 I) + (∫ y in U, first y)) at hf
  rw [heq]
  change _ ≤ 1 - midAreaPrice r U I - h * (1 - midAreaPrice r U (firstRowsAt 0.173 I)) +
    D*b^2 - h₂ * rawT2 b p (volume.restrict U) v + s * (∫ y in U, v y)
  linarith only [ho, mul_le_mul_of_nonneg_left hf hh, mul_le_mul_of_nonneg_left hc hh]


/-- Uniform in all real exponents in the middle window. The bad class is
defined by the actual displacement and may be empty or full. -/
theorem mid_tall_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hz : 2.05 ≤ z)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b) :
    0 ≤ midPlaneBalance r p b (MidTall.h p z) (MidTall.h₂ p z)
      (MidTall.D p z) (MidTall.s p z) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hp' : p ∈ Ioc (1:ℝ) 6.21 := ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have hz0 : 0 < z := by linarith only [hz]
  have hw (b' : ℝ) (hb : b' ∈ Ioc (0:ℝ) 1) : MidTallBudget 1.377 p z b' := by
    rw [show (1.377:ℝ) = 1+0.377 by norm_num]
    exact (mid_budget_eleven_range hp z hz0 b' hb).2 hz
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hF : (1:ℝ) ≤ 1.377 := by norm_num
  obtain ⟨hh, hh₂, _⟩ := mid_physical_signs hp'.1 hz0
  obtain ⟨hm, hv, hl, hvl, hi⟩ := mid_row_data (δ := volume.restrict U)
    hR hs hI hF (MidTall.h p z) (MidTall.s p z)
  refine le_trans ?_ (mid_budget_expand hU hlen hS hUs hR hs hI hr hh)
  rcases hb.1.eq_or_lt with hzero|hpos
  · subst hzero
    obtain ⟨ha,hn,_⟩ := hw 1 (by norm_num)
    obtain ⟨ht,hrow⟩ := mid_no_bad hvl he hF ha
    have hH : 0 ≤ correctedEntropyAt 0.173 U I :=
      le_trans (integral_nonneg fun x => H_nonneg (occ_mem_all (fun _ _ => rowIndicator_mem _ _) x))
        (entropy_le_corrected_at (by norm_num) hU hS hUs hR hs hI)
    have hL : 0 ≤ MidTall.L 1.377 p z :=
      hn.le.trans (sub_le_self _ (mul_nonneg (by norm_num) hh₂))
    dsimp only
    rw [ht]
    unfold MidTall.L at hL
    linarith only [hrow, mul_nonneg hL hH]
  · have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hpos, hb.2⟩
    have hc := hw b hb'
    have hrow := mid_tall_rows hm hv hl hvl hi hb' he hF hp'.1 hz0 hc
    have ho := mid_overlap hU hS hUs hR hs hI hp' hb' he hh₂ hc.2.1 hc.2.2.1
    exact hrow.trans (add_le_add_right ho _)

theorem mid_tall_endpoint {n : ℕ} (hn : 11 ≤ n)
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hz : 2.05 ≤ z) :
    let p := Teichmuller.R n
    let b := (volume.restrict U).real {y | 0 < height 0.173 (I y)}
    0 ≤ midPlaneBalance ((n:ℝ)-2) p b (MidTall.h p z) (MidTall.h₂ p z)
      (MidTall.D p z) (MidTall.s p z) U I := by
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  exact mid_tall_plane hU hlen hS hUs hR hs hI (by linarith only [hn'])
    (Ico_subset_Icc_self (Teichmuller.mid_range hn)) hz rfl

end JointEntropy

