import JointEntropy.LowDeleteCross

/-! Horizontal deletion on the actual measurable sheet: compare entropies
on their own graphs and compare prices only on the retained graph. -/
namespace JointEntropy.Low
open MeasureTheory Set

theorem first_sub_bottom (I : ℝ → Set ℝ) (y : ℝ) :
    firstRows I y ⊆ bottomRows I y :=
  Ioo_subset_Ioo_right (sub_le_self _
    (height_at_bounds (d := 1/6) (by norm_num) _).1)

variable {U : Set ℝ} [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    {I : ℝ → Set ℝ} {S R : ℝ}

omit [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)] in
/-- Fubini for a function of the transverse coordinate. Only sheet
integrability is needed, not integrability against the free coordinate. -/
private theorem delete_reduce {w : ℝ → ℝ}
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hi : Integrable (fun z => w z.2) (sheet U I)) :
    Integrable (fun x => volume.real (transverse U I x) * w x) volume ∧
    (∫ z, w z.2 ∂sheet U I) = ∫ x, volume.real (transverse U I x) * w x := by
  classical
  let E := {z : ℝ × ℝ | z.2 ∈ I z.1}
  let F := E.indicator (fun z => w z.2)
  have hF : Integrable F ((volume.restrict U).prod volume) :=
    (integrable_indicator_iff hI).mpr hi
  have he (x : ℝ) : (∫ y in U, F (y,x)) = volume.real (transverse U I x) * w x := by
    have hm : MeasurableSet {y | x ∈ I y} := measurable_prodMk_right hI
    have heq : (fun y => F (y,x)) = {y | x ∈ I y}.indicator (fun _ => w x) := by
      ext y
      simp only [F, E, indicator_apply, mem_ofPred_eq]
    rw [heq, integral_indicator hm, setIntegral_const, smul_eq_mul,
      measureReal_restrict_apply hm, inter_comm]
    rfl
  constructor
  · exact hF.integral_prod_right.congr (.of_forall he)
  · unfold sheet
    rw [← integral_indicator hI, integral_prod_symm F hF]
    exact integral_congr_ae (.of_forall he)

private theorem delete_volume
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun x => volume.real (transverse U I x)) volume ∧
    (∫ x, volume.real (transverse U I x)) = ∫ y in U, volume.real (I y) := by
  obtain ⟨_, _, hl, _⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  obtain ⟨hi, he⟩ := lift_by_rows (D := U) (w := fun _ => 1) hI hs measurable_const
    (by simpa only [mul_one] using hl)
  obtain ⟨hi', he'⟩ := delete_reduce (U := U) (w := fun _ => 1) hI hi
  simp only [mul_one] at hi' he he'
  exact ⟨hi', he'.symm.trans he⟩

/-- The removed horizontal mass is exactly the vertical displacement
volume. We integrate lengths first, so no logarithms enter this identity. -/
private theorem delete_volume_gap
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    let K := bottomRows I
    let J := firstRows I
    let gap := fun x => volume.real (transverse U K x) - volume.real (transverse U J x)
    Integrable gap volume ∧ (∫ x, gap x) = ∫ y in U, height (1/6) (I y) := by
  intro K J gap
  have hJ := firstRows_graph hR hs hI
  have hsJ (y : ℝ) : J y ⊆ Ioo 0 R := (first_sub_bottom I y).trans (bottom_bounded hR hs y)
  obtain ⟨hik, hek⟩ := delete_volume (U := U) hR (bottom_bounded hR hs) (bottom_graph hI)
  obtain ⟨hij, hej⟩ := delete_volume (U := U) hR hsJ hJ
  obtain ⟨_, _, hl, hv, _⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  have hj (y : ℝ) : volume.real (J y) = volume.real (I y) - height (1/6) (I y) :=
    (first_length hR (hs y)).1
  refine ⟨hik.sub hij, ?_⟩
  unfold gap K
  rw [integral_sub hik hij, hek, hej]
  simp_rw [hj, bottom_length]
  rw [integral_sub hl hv]
  ring

theorem delete_axis
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    let K := bottomRows I
    let J := firstRows I
    let V := ∫ y in U, height (1/6) (I y)
    correctedEntropy U J - correctedEntropy U K ≤ (1+1/6)*V ∧
    (∀ᵐ z ∂sheet U J, crossCost U K z ≤ crossCost U J z) ∧
    Integrable (crossCost U K) (sheet U J) ∧
    (∫ z, crossCost U J z - crossCost U K z ∂sheet U J) ≤ 1.86*V := by
  intro K J V
  let A := transverse U K
  let B := transverse U J
  have hK : MeasurableSet {z : ℝ × ℝ | z.2 ∈ K z.1} := bottom_graph hI
  have hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1} :=
    firstRows_graph hR hs hI
  have hsK : ∀ y, K y ⊆ Ioo 0 R := bottom_bounded hR hs
  have hsJ (y : ℝ) : J y ⊆ Ioo 0 R := (first_sub_bottom I y).trans (hsK y)
  have hA (x : ℝ) : MeasurableSet (A x) := hU.inter (measurable_prodMk_right hK)
  have hB (x : ℝ) : MeasurableSet (B x) := hU.inter (measurable_prodMk_right hJ)
  have hsub (x : ℝ) : B x ⊆ A x := fun y hy => ⟨hy.1, first_sub_bottom I y hy.2⟩
  have hfin (x : ℝ) : volume (A x) ≠ ⊤ :=
    measure_ne_top_of_subset (show A x ⊆ Ioo 0 S from fun _ hy => hUs hy.1) measure_Ioo_lt_top.ne
  have ha (x : ℝ) : volume.real (A x) ≤ 1 := by
    change volume.real (transverse U K x) ≤ 1
    rw [transverse_length hK, row_section hK]
    exact measureReal_le_one
  have hcross (x : ℝ) := delete_cross (hA x) (hB x) (hsub x) (hfin x) (ha x)
  obtain ⟨_, hiK, _⟩ := cross_data hU hS hUs hR hsK hK
  obtain ⟨_, hiJ, _⟩ := cross_data hU hS hUs hR hsJ hJ
  have hsheets : sheet U J ≤ sheet U K := Measure.restrict_mono
    (fun z hz => first_sub_bottom I z.1 hz) le_rfl
  have hiK' := hiK.mono_measure hsheets
  have hiA := (delete_reduce (U := U) (w := fun x => verticalCost (A x)) hK hiK).1
  have hiB := (delete_reduce (U := U) (w := fun x => verticalCost (B x)) hJ hiJ).1
  obtain ⟨hgap, hV⟩ := delete_volume_gap (U := U) hR hs hI
  refine ⟨?_, ?_, hiK', ?_⟩
  · have h := integral_mono (hiB.sub hiA) (hgap.const_mul (1+1/6))
      (fun x => (hcross x).1)
    simp only [Pi.sub_apply, integral_sub hiB hiA, integral_const_mul, hV] at h
    exact h
  · filter_upwards [correctedLength_pos_on_sheet (D := U) hsJ hJ] with z hz
    have hw : 0 < volume.real (B z.2) := pos_of_mul_pos_left hz.2 (Real.exp_pos _).le
    exact delete_cross_mono (hA _) (hB _) (hsub _) (hfin _) hw
  · obtain ⟨hi, he⟩ := delete_reduce (U := U)
      (w := fun x => verticalCost (B x) - verticalCost (A x)) hJ (hiJ.sub hiK')
    have h := integral_mono hi (hgap.const_mul 1.86) (fun x => (hcross x).2)
    rw [integral_const_mul, hV] at h
    exact he.le.trans h

end JointEntropy.Low
