import JointEntropy.HexDirectData

/-! Move the original vertical label to the actual first-height label
without changing the transverse argument or the support. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex
variable {U : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ}

theorem first_length (A : Set ℝ) :
    let B := Ioo 0 (firstHeightAt 0.157 A)
    volume.real B = firstHeightAt 0.157 A ∧ height 0.157 B = 0 ∧
      verticalCost B = -Real.log (firstHeightAt 0.157 A) := by
  intro B
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : height 0.157 A ≤ volume.real A/2 := (height_bounds A).2.trans_eq (by field_simp)
  have hh : 0 ≤ firstHeightAt 0.157 A := sub_nonneg.mpr (hu.trans (half_le_self measureReal_nonneg))
  have hl : volume.real B = firstHeightAt 0.157 A := by
    rw [show B = Ioo 0 (firstHeightAt 0.157 A) from rfl, Real.volume_real_Ioo_of_le hh, sub_zero]
  have hv : height 0.157 B = 0 := by
    unfold height B
    rw [displacement_div_eq_prefixHeight measurableSet_Ioo measure_Ioo_lt_top.ne hc]
    exact prefixHeight_self (by positivity : 0 ≤ (0.157:ℝ)/(2*Real.log 2)) initialRow_mem
      ⟨firstHeightAt 0.157 A, hh⟩ (rowIndicator_binary _)
  exact ⟨hl, hv, by rw [verticalCost_eq, hv, hl]; simp⟩

theorem delete_gap (A : Set ℝ) :
    let f := prefixGap (volume.real A) (height 0.157 A)
    0 ≤ f ∧ verticalCost A - verticalCost (Ioo 0 (firstHeightAt 0.157 A)) = f := by
  intro f
  have hl : 0 ≤ volume.real A := measureReal_nonneg
  have hv : height 0.157 A ∈ Icc 0 (volume.real A / 2) := by
    have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact ⟨(height_bounds A).1, (height_bounds A).2.trans_eq (by field_simp)⟩
  refine ⟨(mid_gap_bounds hl hv).1, ?_⟩
  rw [verticalCost_eq A, (first_length A).2.2, firstHeightAt]
  unfold f prefixGap
  rcases hl.eq_or_lt with h | h
  · have hz : height 0.157 A = 0 := by linarith only [hv.1, hv.2, h]
    rw [hz]
    simp [← h]
  have hpos : 0 < volume.real A - height 0.157 A := by linarith only [h,hv.2]
  have he : 1-height 0.157 A / volume.real A =
      (volume.real A - height 0.157 A) / volume.real A := by
    rw [sub_div, div_self h.ne']
  rw [he, Real.log_div hpos.ne' h.ne']
  ring

theorem first_label [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite) :
    let J := firstRowsAt 0.157 I
    let F := fun z : ℝ × ℝ => price (verticalCost (I z.1)-crossCost U J z)
    Integrable F (sheet U J) ∧
    (∫ z, F z ∂sheet U J) - areaPrice U J ≤
      ∫ y in U, 2.0472*(volume.real (I y)-height 0.157 (I y))*
        prefixGap (volume.real (I y)) (height 0.157 (I y)) := by
  intro J F
  let G := fun z : ℝ × ℝ => price (verticalCost (J z.1)-crossCost U J z)
  let f := fun y => prefixGap (volume.real (I y)) (height 0.157 (I y))
  let H := fun y => 2.0472*f y
  have hj := first_graph hI hf
  have hjs := first_sub hs
  have hjf := first_range hf
  have hl (y : ℝ) : volume.real (J y) = firstHeightAt 0.157 (I y) := (first_length (I y)).1
  have hfw {K : ℝ → Set ℝ} (hk : (range K).Finite) :
      (range (fun y => verticalCost (K y))).Finite := by
    refine (hk.image verticalCost).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨K y, mem_range_self _, rfl⟩
  have hF : Integrable F (sheet U J) := label_integrable
    (I := J) (w := fun y => verticalCost (I y)) hU hjs hj hjf
    (label_measurable hI hf verticalCost) (hfw hf)
  have hG : Integrable G (sheet U J) := label_integrable
    (I := J) (w := fun y => verticalCost (J y)) hU hjs hj hjf
    (label_measurable hj hjf verticalCost) (hfw hjf)
  have hf' : Measurable H := label_measurable (I := I) hI hf
    (fun A => 2.0472*prefixGap (volume.real A) (height 0.157 A))
  have hu : volume U ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  have hi : Integrable (fun y => volume.real (J y)*H y) (volume.restrict U) := by
    simp_rw [hl]
    exact Pairing.finite_labels hu hI hf (fun A => firstHeightAt 0.157 A*
      (2.0472*prefixGap (volume.real A) (height 0.157 A)))
  obtain ⟨hh,he⟩ := lift_by_rows (I := J) (w := H) hj hjs hf' hi
  have hd (z : ℝ × ℝ) : F z-G z ≤ H z.1 := by
    obtain ⟨h₀,h₁⟩ := delete_gap (I z.1)
    have heq : verticalCost (I z.1)-crossCost U J z -
        (verticalCost (J z.1)-crossCost U J z) = f z.1 := by
      rw [sub_sub_sub_cancel_right]
      exact h₁
    have hle := sub_nonneg.mp (h₀.trans_eq heq.symm)
    exact (price_slope_le hle).trans_eq (congrArg (2.0472 * ·) heq)
  refine ⟨hF, ?_⟩
  change (∫ z, F z ∂sheet U J) - (∫ z, G z ∂sheet U J) ≤ _
  rw [← integral_sub hF hG]
  refine (integral_mono (hF.sub hG) hh hd).trans_eq (he.trans ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  change volume.real (J y)*H y = 2.0472*firstHeightAt 0.157 (I y)*f y
  rw [hl]
  unfold H
  ring

end JointEntropy.Hex
