import JointEntropy.HexLargeDefs
import JointEntropy.HexOriginal
import JointEntropy.PriceArea

/-! Integrate the unused premium over bad rows only. At b=1 the
good law is the zero measure, not a conditional probability. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Hex

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R b : ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

def residue (b md mg g u : ℝ) := (1-b)*mg*(1-g)+b*md*(1-u)

def badRefund (b md mg : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) :=
  let δ := (volume : Measure ℝ).restrict U
  let v := fun y => height 0.157 (I y)
  if 0 < v z.1 then
    residue b md mg (occ (goodLaw δ v) (rows I) z.2) (occ (badLaw δ v) (rows I) z.2)
  else 0

theorem large_one (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun _ => (1:ℝ)) (sheet U I) := by
  obtain ⟨_, _, hi, _⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  exact (lift_by_rows (D := U) (w := fun _ => 1) hI hs measurable_const
    (by simpa only [mul_one] using hi)).1

private theorem good_column {δ : Measure ℝ} [IsProbabilityMeasure δ] {v : ℝ → ℝ}
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hm : Measurable v) (hv : ∀ y, 0 ≤ v y)
    (he : δ.real {y | 0 < v y} = b) (hb : b ≤ 1) :
    Measurable (occ (goodLaw δ v) (rows I)) ∧
      ∀ x, occ (goodLaw δ v) (rows I) x ∈ Icc (0:ℝ) 1 := by
  rcases hb.eq_or_lt with h | h
  · have hm' : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
    have hzero : δ {y | 0 < v y}ᶜ = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      rw [probReal_compl_eq_one_sub hm', he, h, sub_self]
    have hz : goodLaw δ v = 0 := by
      rw [goodLaw, Measure.restrict_eq_zero.mpr hzero, smul_zero]
    rw [hz, show occ 0 (rows I) = (fun _ => 0) by funext x; simp [occ]]
    exact ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hi := (good_data hm hv h he).1
  exact ⟨(rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable,
    occ_mem_all (fun i x => rowIndicator_mem (I i) x)⟩

theorem large_columns
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (he : Grid.Six.badWidth U I = b) (hb : b ∈ Ioc (0:ℝ) 1) :
    let δ := (volume : Measure ℝ).restrict U
    let v := fun y => height 0.157 (I y)
    let G := occ (goodLaw δ v) (rows I)
    let Q := occ (badLaw δ v) (rows I)
    Measurable G ∧ Measurable Q ∧ (∀ x, G x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, Q x ∈ Icc (0:ℝ) 1) ∧
      ∀ x, volume.real (transverse U I x) = (1-b)*G x+b*Q x := by
  intro δ v G Q
  obtain ⟨hm,hi,_⟩ := original_row_data hR hs hI he
  have hv : ∀ y, 0 ≤ v y := fun _ => (height_bounds _).1
  change δ.real {y | 0 < v y} = b at he
  have hbad := (bad_data hm hi hv hb.1 he).1
  obtain ⟨hG,hG'⟩ := good_column hI hm hv he hb.2
  refine ⟨hG, (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable,
    hG', occ_mem_all (fun i x => rowIndicator_mem (I i) x), ?_⟩
  intro x
  rw [transverse_length hI]
  apply mixture hm _ he x
  exact fun x => binary_integrable ((rows_measurable hI).comp measurable_prodMk_right)
    (fun y => rowIndicator_binary (I y) x)

theorem badRefund_integral
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (he : Grid.Six.badWidth U I = b) (hb : b ∈ Ioc (0:ℝ) 1) (md mg : ℝ) :
    Integrable (badRefund b md mg U I) (sheet U I) ∧
      (∫ z, badRefund b md mg U I z ∂sheet U I) = extra b md mg R U I := by
  classical
  let δ := (volume : Measure ℝ).restrict U
  let v := fun y => height 0.157 (I y)
  let G := occ (goodLaw δ v) (rows I)
  let Q := occ (badLaw δ v) (rows I)
  let r := fun x => residue b md mg (G x) (Q x)
  let F := {z : ℝ × ℝ | z.2 ∈ I z.1}.indicator (badRefund b md mg U I)
  obtain ⟨hG,hQ,hG',hQ',_⟩ := large_columns hR hs hI he hb
  have hm : Measurable v := (original_row_data hR hs hI he).1
  have hm' : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
  have hr : Measurable r := (measurable_const.mul (measurable_const.sub hG)).add
    (measurable_const.mul (measurable_const.sub hQ))
  have hprice : Measurable (badRefund b md mg U I) :=
    (hr.comp measurable_snd).ite (measurable_fst hm') measurable_const
  have hi : Integrable (badRefund b md mg U I) (sheet U I) := by
    refine ((large_one hR hs hI).const_mul (|(1-b)*mg|+|b*md|)).mono'
      hprice.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, mul_one]
    dsimp only [badRefund]
    split
    · unfold residue
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul (b*md)]
      apply add_le_add
      · exact mul_le_of_le_one_right (abs_nonneg _) (by
          rw [abs_of_nonneg (sub_nonneg.mpr (hG' z.2).2)]
          exact sub_le_self _ (hG' z.2).1)
      · exact mul_le_of_le_one_right (abs_nonneg _) (by
          rw [abs_of_nonneg (sub_nonneg.mpr (hQ' z.2).2)]
          exact sub_le_self _ (hQ' z.2).1)
    · rw [abs_zero]
      positivity
  refine ⟨hi, ?_⟩
  have hfi : Integrable F (δ.prod volume) := (integrable_indicator_iff hI).mpr hi
  unfold sheet
  rw [← integral_indicator hI, integral_prod_symm F hfi]
  change (∫ x, ∫ y, F (y,x) ∂δ) = ∫ x in Ioo 0 R, bonus b md mg (G x) (Q x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have heq : (fun y => F (y,x)) =
        (fun y => {y | 0 < v y}.indicator (fun y => rows I y x) y * r x) := by
      funext y
      by_cases hy : 0 < height 0.157 (I y) <;> by_cases hx : x ∈ I y <;>
        simp [F, badRefund, G, Q, r, v, δ, rows, rowIndicator, hx, hy, indicator_apply]
    change (∫ y, F (y,x) ∂δ) = bonus b md mg (G x) (Q x)
    rw [heq, integral_mul_const, integral_indicator hm', ← undo_law]
    change δ.real {y | 0 < v y} = b at he
    rw [he]
    change b*Q x*r x = _
    unfold r residue bonus
    ring
  · intro x hx
    have hzero : Q x = 0 := by
      unfold Q occ
      exact integral_eq_zero_of_ae (.of_forall fun y =>
        indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ)))
    simp [hzero, bonus]

end JointEntropy.Hex

