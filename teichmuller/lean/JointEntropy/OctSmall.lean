import JointEntropy.OctLarge
import JointEntropy.OctRows
import JointEntropy.LowCompression
import JointEntropy.LowDelete
import JointEntropy.NarrowSplit
import JointEntropy.OctShare

/-! The physical sheet at n=9. The small-height argument uses the
paired defect once, on the portion h only. -/
open MeasureTheory Set
namespace JointEntropy.Oct
variable {q p z b M R : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

private theorem original_eq (P : Low.Tariff) (A : Set ℝ) :
    1-volume.real A*Low.removedCost P A =
      psi (volume.real A) - volume.real A * positivePrice P.F
        (2*Real.log 2*height (1/6) A/volume.real A - Real.log (volume.real A)) -
        2*Real.log 2*height (1/6) A := by
  have h : volume.real A * verticalCost A =
      -volume.real A * Real.log (volume.real A) + 2*Real.log 2*height (1/6) A :=
    corrected_section A
  rw [← verticalCost_eq, psi, Low.removedCost]
  linarith only [h]

private theorem short_account {w h g h₂ D b s c t A B E V O W X : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ 1-h) (hh₂ : 0 ≤ h₂)
    (ho : E + O ≤ 1-A) (hc : c*V ≤ E)
    (hd : g - B ≤ W + (1+1/6+1.86*0.613)*V) (ht : t ≤ 5.70*V)
    (hJ : w = h*(1+1/6+1.86*0.613)+5.70*h₂) (hX : A-g ≤ 0.27*X)
    (hr : 0 ≤ D*b^2 + (1-h)*O - h*W + (s-w+(1-h)*c)*V - 0.27*h*X) :
    0 ≤ 1-A-h*(1-B)+D*b^2-h₂*t+s*V := by
  rw [hJ] at hr
  linarith only [hr, mul_le_mul_of_nonneg_left (add_le_add_left hc O |>.trans ho) ha,
    mul_le_mul_of_nonneg_left hd hh, mul_le_mul_of_nonneg_left ht hh₂,
    mul_le_mul_of_nonneg_left hX hh]

theorem small_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hq : admissible q) (hp : p ∈ Icc (6.696:ℝ) 6.697) (hz : z ∈ Ioc (0:ℝ) 2.5)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    0 ≤ Low.planeBalance (tariff hq) p b (H₁ p z) (H₂ p z) (D p z) (S p z) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hp' : 1 < p := by linarith only [hp.1]
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨hh,hh₂,_⟩ := physical_signs hp' hz.1
  obtain ⟨_,hm,_,hv,_,hvl⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  have ht := (rawT2_volume hm hv (fun y => (hvl y).1) hp' he).trans
    (mul_le_mul_of_nonneg_right (show p-1 ≤ 5.70 by linarith only [hp.2])
      (integral_nonneg fun y => (hvl y).1))
  have hd := Low.delete_bound hU hS hUs hR hs hI (tariff hq)
  rw [show (tariff hq).F - 1 = 0.613 by change (1.613:ℝ) - 1 = _; norm_num] at hd
  have hpc : Pairing.Controlled
      (⟨1/6,(tariff hq).F-1,0.27,by norm_num,sub_nonneg.mpr (tariff hq).lower,by norm_num⟩ :
        Pairing.Plan) (Low.price (tariff hq)) (Low.offset (tariff hq)) := by
    convert paired hq using 2 <;> norm_num [plan,tariff]
  have hcom := Low.compressed (P := tariff hq) (by norm_num : (0:ℝ) ≤ 0.27)
    hpc hU hlen hS hUs hR hs hI hf
  have ha := ((budget hp z hz.1 1 (by norm_num)).1 hz.2).1
  rcases hb.1.eq_or_lt with h0|hb0
  · subst h0
    have hnull : ∀ᵐ y ∂volume.restrict U, height (1/6) (I y) = 0 := by
      have hzero := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
      have hz' : ∀ᵐ y ∂volume.restrict U, ¬ 0 < height (1/6) (I y) :=
        ae_iff.mpr (by simpa using hzero)
      filter_upwards [hz'] with y hy
      exact le_antisymm (not_lt.mp hy) (hvl y).1
    have hV : (∫ y in U, height (1/6) (I y)) = 0 := integral_eq_zero_of_ae hnull
    have hW : (∫ y in U, Low.deleteBill (tariff hq) (I y)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hnull] with y hy
      change Low.deleteBill (tariff hq) (I y) = 0
      unfold Low.deleteBill
      rw [hy]
      simp [prefixGap]
    have hA := projection (budget (by norm_num)) hU hlen hS hUs hR hs hI hq
    dsimp only at hA
    rw [he] at hA
    rw [hW, hV] at hd
    rw [hV] at ht
    have hm0 : (∫ y in U, min (volume.real (I y)) (12*Real.log 2*height (1/6) (I y))) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hnull] with y hy
      change min (volume.real (I y)) (12*Real.log 2*height (1/6) (I y)) = 0
      rw [hy, mul_zero, min_eq_right measureReal_nonneg]
    rw [hm0] at hcom
    unfold Low.planeBalance
    dsimp only
    rw [hV]
    linarith only [mul_le_mul_of_nonneg_left hA ha.le,
      mul_le_mul_of_nonneg_left hd hh, mul_le_mul_of_nonneg_left hcom hh, mul_le_mul_of_nonneg_left ht hh₂]
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hb0,hb.2⟩
  obtain ⟨hT, halloc⟩ := mid_corrected_allocation hU hS hUs hR hs hI hp hb' he
  have hr : 0 < rho := by unfold rho; have := Real.log_two_gt_d9; positivity
  have hcap : 0 ≤ cap rho b := le_min
    (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2)) (price_nonneg hb)
  have hr' := ((le_cap_iff hr).mp (le_refl (cap rho b))).1
  have hc : cap rho b * (∫ y in U, height (1/6) (I y)) ≤ correctedEntropy U I :=
    (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (by linarith only [hr', hb.1]) (by norm_num : (0:ℝ) ≤ 0.89)) hT)).trans
        (halloc _ ⟨hcap,le_rfl⟩)
  have ho := Low.area_original_le hU hS hUs hR hs hI (tariff hq)
  dsimp only at ho
  simp_rw [← original_eq] at ho
  have hw := delete_budget hR hs hI hf hq hp hz he hb'
  exact short_account (w := J p z) hh ha.le hh₂ ho hc hd ht rfl hcom hw

end JointEntropy.Oct


