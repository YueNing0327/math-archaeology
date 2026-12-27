import JointEntropy.HexZero
import JointEntropy.HexOriginal
import JointEntropy.HexDirectData

/-! The zero-bad-width case of six-small §1. The two drawings agree
modulo null sets, both vertically and horizontally. We do not normalize
by b or by the measure of any section. -/

open MeasureTheory Set
namespace JointEntropy.Hex

variable {U : Set ℝ} {I J : ℝ → Set ℝ} {p z R S : ℝ}

private theorem vertical_congr {A B : Set ℝ} (h : A =ᵐ[volume] B) :
    verticalCost A = verticalCost B := by
  have hh : height 0.157 A = height 0.157 B := by
    unfold height
    congr 1
    apply iInf_congr
    intro t
    have ht : Ioo 0 t.val =ᵐ[volume] Ioo 0 t.val := .rfl
    rw [measureReal_congr (h.diff ht), measureReal_congr (ht.diff h)]
  rw [verticalCost_eq, verticalCost_eq, hh, measureReal_congr h]

/-- A.e. equality of sections on the base passes through the transverse
correction and the integral over the actual sheet. -/
theorem areaPrice_congr (hU : MeasurableSet U)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1})
    (h : ∀ᵐ y ∂volume.restrict U, I y =ᵐ[volume] J y) :
    areaPrice U I = areaPrice U J := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1 ↔ z.2 ∈ J z.1} := by
    convert (hI.inter hJ).union (hI.compl.inter hJ.compl) using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have hr : ∀ᵐ y ∂volume.restrict U, ∀ᵐ x ∂volume, x ∈ I y ↔ x ∈ J y :=
    h.mono fun _ hy => hy.mem_iff
  have he : sheet U I = sheet U J := by
    apply Measure.restrict_congr_set
    exact Filter.eventuallyEqSet_iff.mpr ((Measure.ae_prod_iff_ae_ae hm).mpr hr)
  have ht : ∀ᵐ x ∂volume, transverse U I x =ᵐ[volume] transverse U J x := by
    have hv := (Measure.ae_ae_comm (p := fun y x => x ∈ I y ↔ x ∈ J y) hm).mp hr
    filter_upwards [hv] with x hx
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [(ae_restrict_iff' hU).mp hx] with y hy
    exact and_congr_right hy
  rw [areaPrice, areaPrice, he]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hy hx
  simp only [crossCost, vertical_congr hy, vertical_congr hx]

private theorem good_income {A : Set ℝ} (hv : height 0.157 A = 0) :
    0 ≤ 1-volume.real A*(1+verticalCost A+positivePrice 2.0472 (verticalCost A)) +
      Cb 0 * height 0.157 A := by
  rw [hv, mul_zero, add_zero, sub_nonneg]
  rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with hl | hl
  · simp [← hl]
  have h : 1+verticalCost A+positivePrice 2.0472 (verticalCost A) ≤ Real.exp (verticalCost A) := by
    linarith only [positivePrice_le_exp (by norm_num : (1:ℝ) ≤ 2.0472) (verticalCost A)]
  refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
  rw [verticalCost_row, hv, zero_div, mul_zero, add_zero, Real.exp_neg, Real.exp_log hl,
    mul_inv_cancel₀ hl.ne']

theorem empty_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : 1 < p) (hz : 0 < z) (he : Grid.Six.badWidth U I = 0) :
    0 ≤ zeroBalance p z 0 U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hnull : volume.restrict U {y | 0 < height 0.157 (I y)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  have hv : ∀ᵐ y ∂volume.restrict U, height 0.157 (I y) = 0 :=
    (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun y hy =>
      le_antisymm (not_lt.mp hy) (height_bounds _).1
  have heq : areaPrice U I = areaPrice U (firstRowsAt 0.157 I) :=
    areaPrice_congr hU hI (first_graph hI hf) (hv.mono fun y hy =>
      ae_first_of_zero (measurable_prodMk_left hI) (hs y) hy)
  have hzero : (∫ y in U, height 0.157 (I y)) = 0 :=
    (integral_congr_ae (g := fun _ => 0) hv).trans (integral_zero _ _)
  have hpay : 0 ≤ 1-areaPrice U I := by
    refine le_trans (add_nonneg ?_ ?_) (original_le hU hlen hS hUs hR hs hI hf he)
    · exact integral_nonneg_of_ae (hv.mono fun _ hy => good_income hy)
    · exact integral_nonneg fun x => mul_nonneg
        (mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
        (height_bounds _).1
  rw [zeroBalance, ← heq, hzero, mul_zero, add_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),
    mul_zero, add_zero, ← one_sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (h₁_mem hp hz).2) hpay

end JointEntropy.Hex
