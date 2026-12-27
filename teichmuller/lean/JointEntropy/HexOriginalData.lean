import JointEntropy.HexSmallDefs
import JointEntropy.HexGridTest
import JointEntropy.SheetIntegral

/-!
# six-small.md §1: pure occupancy and horizontal displacement

The overlap charge uses the dimension-free allocation at auxiliary
exponent 2, not the actual physical exponent. Discarding the nonnegative
second term leaves precisely Cb times the integrated height. We take
d = 0.157 throughout; no lower bound 1/6 on the price is used.
-/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Hex

private theorem original_rate : rate 0.157 ∈ Ioc (0:ℝ) (1/8) := by
  have hc : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨div_pos (by norm_num) hc, (div_le_iff₀ hc).mpr (by linarith only [Real.log_two_gt_d9])⟩

private theorem original_transverse_height {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => height 0.157 (transverse D I x)) ∧
    Integrable (fun x => height 0.157 (transverse D I x)) volume := by
  have ht : MeasurableSet {z : ℝ × ℝ | z.2 ∈ transverse D I z.1} :=
    (measurable_snd hD).inter (measurable_swap hI)
  have hsub : ∀ x, transverse D I x ⊆ Ioo 0 S := fun _ _ hy => hDs hy.1
  have he := row_height hS hsub ht (show (0:ℝ) ≤ 0.157 by norm_num)
  have h01 : ∀ x y, rows (transverse D I) x y ∈ Icc (0:ℝ) 1 :=
    fun _ _ => rowIndicator_mem _ _
  constructor
  · simp_rw [he]
    exact initialHeight_measurable original_rate.1.le (rows_measurable ht) h01
  · have hsup : support (fun x => height 0.157 (transverse D I x)) ⊆ Ioo 0 R := by
      intro x hx
      by_contra h
      have hzero : transverse D I x = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      apply hx
      obtain ⟨hl, hu⟩ := height_bounds (transverse D I x)
      exact le_antisymm (by simpa [hzero] using hu) hl
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    simp_rw [he]
    exact initialHeight_integrable original_rate.1.le (rows_measurable ht) h01

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

theorem original_cross_data (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∀ z, 0 ≤ crossCost D I z) ∧ Integrable (crossCost D I) (sheet D I) ∧
    (∫ z, crossCost D I z ∂sheet D I) =
      entropy volume (occ (volume.restrict D) (rows I)) +
        ∫ x, feeAt 0.157 (transverse D I x) := by
  classical
  let A := transverse D I
  let β := fun x => volume.real (A x)
  let C := fun x => -Real.log (correctedLengthAt 0.157 (A x))
  let B := fun x => {y | x ∈ I y}
  let F := {z : ℝ × ℝ | z.2 ∈ I z.1}.indicator (crossCost D I)
  have hB (x : ℝ) : MeasurableSet (B x) := measurable_prodMk_right hI
  have hlen (x : ℝ) : (volume.restrict D).real (B x) = β x := by
    rw [measureReal_restrict_apply (hB x), inter_comm]
    rfl
  have h01 (x : ℝ) : β x ∈ Icc (0:ℝ) 1 := by
    rw [← hlen]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hβ : Measurable β := by
    unfold β A
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  obtain ⟨hm, hv⟩ := original_transverse_height hD hS hDs hs hI
  refine ⟨?_, ?_⟩
  · intro z
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    · refine (mul_le_of_le_one_right (h01 z.2).1 (Real.exp_le_one_iff.mpr ?_)).trans (h01 z.2).2
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
        (by exact mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
        (height_bounds (A z.2)).1)) (h01 z.2).1
  have hC : Measurable C :=
    (hβ.mul (((measurable_const.mul hm).neg.div hβ).exp)).log.neg
  have hF : Measurable F := (hC.comp measurable_snd).indicator hI
  have hslice (x : ℝ) : (fun y => F (y,x)) = (B x).indicator (fun _ => C x) := by
    funext y
    simp only [F, B, indicator_apply, mem_ofPred_eq]
    rfl
  have he : Integrable (fun x => H (β x)) volume := by
    have hsup : support (fun x => H (β x)) ⊆ Ioo 0 R := by
      intro x hx
      by_contra h
      have hz : A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      exact hx (by simp [β, hz])
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    have hb : Integrable β (volume.restrict (Ioo 0 R)) := by
      refine Integrable.of_bound hβ.aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
      exact (h01 x).2
    exact integrable_entropy hb h01
  have hi : Integrable (fun x => β x * C x) volume := by
    dsimp only [β, C]
    simp_rw [corrected_section]
    exact he.add (hv.const_mul _)
  have hiF : Integrable F ((volume.restrict D).prod volume) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      rw [hslice]
      exact (integrable_const _).indicator (hB x)
    · refine hi.norm.congr ?_
      filter_upwards with x
      change ‖β x * C x‖ = ∫ y in D, ‖(fun t => F (t,x)) y‖
      rw [hslice, norm_mul, Real.norm_eq_abs (β x), abs_of_nonneg (h01 x).1]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hB x), setIntegral_const, smul_eq_mul, hlen]
  refine ⟨(integrable_indicator_iff hI).mp hiF, ?_⟩
  unfold sheet
  rw [← integral_indicator hI, integral_prod_symm F hiF]
  unfold entropy feeAt
  simp_rw [← transverse_length hI]
  rw [← integral_add he (hv.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y in D, F (y,x)) = _
  rw [hslice, integral_indicator (hB x), setIntegral_const, smul_eq_mul, hlen]
  exact corrected_section (A x)

/-- The good/bad overlap without a height kernel. At b = 0 there
is no conditional measure to form; both sides are still defined. -/
theorem original_row_data {b : ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (he : Grid.Six.badWidth D I = b) :
    let v := fun y => height 0.157 (I y)
    Measurable v ∧ Integrable v (volume.restrict D) ∧
      Cb b * (∫ y in D, v y) ≤ entropy volume (occ (volume.restrict D) (rows I)) := by
  intro v
  let δ := (volume : Measure ℝ).restrict D
  let ξ := (volume : Measure ℝ).restrict (Ioo 0 R)
  have hdef : ∀ y, v y = prefixHeight ξ (rate 0.157) initialRow (rows I y) :=
    row_height hR hs hI (by norm_num)
  have hf := rows_measurable hI
  have h01 : ∀ y x, rows I y x = 0 ∨ rows I y x = 1 := fun _ => rowIndicator_binary _
  obtain ⟨hm,hi,hv,hgeo⟩ := initial_data (δ := δ) original_rate.1.le hf h01 hdef
  refine ⟨hm, hi, ?_⟩
  change δ.real {y | 0 < v y} = b at he
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc : Cb b = cap (rate 0.157) b := by
    rw [Cb, cap, rate, one_div, inv_div, JointEntropy.price]
  rw [hc]
  have hcap : 0 ≤ cap (rate 0.157) b :=
    le_min (mul_nonneg (one_div_nonneg.mpr original_rate.1.le) (sub_nonneg.mpr hb.2))
      (price_nonneg hb)
  rcases hb.1.eq_or_lt with hzero | hb₀
  · have h : cap (rate 0.157) b ≤ 0 := by
      refine (min_le_right _ _).trans ?_
      simp [← hzero, JointEntropy.price]
    rw [le_antisymm h hcap, zero_mul]
    exact integral_nonneg fun x => H_nonneg
      (occ_mem_all (fun y x => rowIndicator_mem (I y) x) x)
  have hbad := (bad_data hm hi hv hb₀ he).1
  have h := full_allocation ⟨hb₀,hb.2⟩ he (by norm_num : (2:ℝ) ∈ Ioc 1 6)
    original_rate ⟨hcap, le_rfl⟩ hf h01 hm hi hv hgeo
  rw [rawT2_eq 2 hm hi hv hb₀ he] at h
  have hprice := ((le_cap_iff original_rate.1).mp (le_refl (cap (rate 0.157) b))).1
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  rw [entropy_restrict (μ := volume) hsupp]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (sub_nonneg.mpr (hprice.trans (sub_le_self _ hb.1))) (by norm_num))
    (T2_nonneg hb.1 (by norm_num : (1:ℝ) < 2)))) h

end JointEntropy.Hex

