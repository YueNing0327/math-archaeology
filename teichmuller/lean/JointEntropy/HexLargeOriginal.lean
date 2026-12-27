import JointEntropy.HexLargeOriginalExtra
import JointEntropy.HexLargePremium
import JointEntropy.HexLargeFirstRaw

/-!
# six-large.md §1 (2), on the original sheet

The column refund is charged only at bad-row occupied points, before
integrating the full corrected transverse entropy. Empty rows are
included in the row identity and require no division by their length.
-/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R b md mg : ℝ}

private def boostedLabel (b md mg : ℝ) (A : Set ℝ) :=
  1+verticalCost A+
    (if 0 < height 0.157 A then boostPrice b md mg (verticalCost A)
      else positivePrice 2.0472 (verticalCost A))

private theorem original_label (b md mg : ℝ) (A : Set ℝ) :
    original b md mg (volume.real A) (height 0.157 A) =
      1-volume.real A*boostedLabel b md mg A := by
  have hv : -Real.log (volume.real A)+2*Real.log 2*(height 0.157 A/volume.real A) =
      verticalCost A := by rw [verticalCost_eq]; ring
  have he : volume.real A * verticalCost A =
      -volume.real A*Real.log (volume.real A)+2*Real.log 2*height 0.157 A :=
    corrected_section A
  dsimp only [original, boostedLabel, psi]
  rw [hv]
  linarith only [he]

private theorem boosted_point (A C : Set ℝ) {s u : ℝ}
    (hm : Modes md mg) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ verticalCost C) (hl : 0 < correctedLength C)
    (he : volume.real C = (1-b)*s+b*u) :
    price (verticalCost A-verticalCost C) ≤
      boostedLabel b md mg A-verticalCost C-
        (if 0 < height 0.157 A then residue b md mg s u else 0) := by
  unfold boostedLabel
  split
  · have hv : 0 < volume.real C := pos_of_mul_pos_left hl (Real.exp_pos _).le
    have hL : 0 < correctedLengthAt 0.157 C := mul_pos hv (Real.exp_pos _)
    have hle : correctedLengthAt 0.157 C ≤ (1-b)*s+b*u := by
      refine le_trans ?_ he.le
      apply mul_le_of_le_one_right hv.le
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (height_bounds C).1)) hv.le)
    have h := boost_bound hm hb hg hu hL hle (verticalCost A)
    rw [show verticalCost C = -Real.log (correctedLengthAt 0.157 C) by rfl, sub_neg_eq_add]
    unfold sixP at h
    unfold price residue
    linarith only [h]
  · have h := positivePrice_mono (by norm_num : (1:ℝ) ≤ 2.0472) (sub_le_self (verticalCost A) hC)
    unfold price
    linarith only [h,sixNegative_nonneg (-(verticalCost A-verticalCost C))]

theorem large_original
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) (he : Grid.Six.badWidth U I = b)
    (hb : b ∈ Ioc (0:ℝ) 1) (hm : Modes md mg) :
    (∫ y in U, original b md mg (volume.real (I y)) (height 0.157 (I y))) +
      correctedEntropyAt 0.157 U I + extra b md mg R U I ≤ 1-areaPrice U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hu : volume U ≠ ⊤ := by rw [hlen]; simp
  let W := fun y => boostedLabel b md mg (I y)
  have hwm : Measurable W := label_measurable hI hf (boostedLabel b md mg)
  have hwi : Integrable (fun y => volume.real (I y)*W y) (volume.restrict U) :=
    Pairing.finite_labels hu hI hf (fun A => volume.real A*boostedLabel b md mg A)
  obtain ⟨hW,heW⟩ := lift_by_rows hI hs hwm hwi
  have hfw : (range (fun y => verticalCost (I y))).Finite := by
    refine (hf.image verticalCost).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨I y, mem_range_self _, rfl⟩
  have hp := label_integrable (w := fun y => verticalCost (I y)) hU hs hI hf
    (label_measurable hI hf verticalCost) hfw
  obtain ⟨hT,ht,_⟩ := original_cross_data hU hS hUs hs hI
  obtain ⟨hr,her⟩ := badRefund_integral hR hs hI he hb md mg
  obtain ⟨_,_,hG,hQ,hβ⟩ := large_columns hR hs hI he hb
  have hbound : areaPrice U I ≤ (∫ y in U, volume.real (I y)*W y) -
      correctedEntropyAt 0.157 U I - extra b md mg R U I := by
    have hsub : Integrable (fun z => W z.1 - crossCost U I z) (sheet U I) := hW.sub ht
    rw [← heW, ← cross_eq_corrected hI ht, ← her, ← integral_sub hW ht,
      ← integral_sub hsub hr]
    refine integral_mono_ae hp (hsub.sub hr) ?_
    filter_upwards [correctedLength_pos_on_sheet (D := U) hs hI] with z hz
    exact boosted_point (I z.1) (transverse U I z.2) hm (Ioc_subset_Icc_self hb)
      (hG z.2) (hQ z.2) (hT z) hz.2 (hβ z.2)
  simp_rw [original_label]
  change (∫ y in U, 1-volume.real (I y)*W y) + _ + _ ≤ _
  rw [integral_sub (integrable_const _) hwi, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith only [hbound]

end JointEntropy.Hex

