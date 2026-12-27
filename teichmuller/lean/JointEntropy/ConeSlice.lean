import JointEntropy.AngularDefs

/-! Disintegrate a physical rectangular cone along its dominant coordinate.
The face measure already contains the (n-1)-dimensional area factor. -/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {s : Point n}

private theorem cone_slice_measurable (s : Point n) (k : Fin n) :
    MeasurableSet (cone s k) := by
  unfold cone
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (show Measurable (scaleAt s j) by unfold scaleAt; fun_prop)
    (show Measurable (scaleAt s k) by unfold scaleAt; fun_prop)

private theorem other_side_iff (hs : ∀ i, 0 < s i) (k j : Fin n)
    {x : Point n} {t : ℝ} (hx : x k = t) :
    x j ∈ Ioo ((-faceSize s k t) j) (faceSize s k t j) ↔
      scaleAt s j x < scaleAt s k x := by
  rw [Pi.neg_apply, mem_Ioo, ← abs_lt, scaleAt, scaleAt, hx, div_lt_iff₀ (hs j)]
  rfl

/-- The product of open tangential sides and a Dirac mass in direction k
is concentrated on the strict cone. This includes the zero slice. -/
theorem faceLaw_on_cone_all (hs : ∀ i, 0 < s i) (k : Fin n) (t : ℝ) :
    ∀ᵐ x ∂faceLaw s k t, x ∈ cone s k ∧ x k = t := by
  let l := -faceSize s k t
  let r := faceSize s k t
  have ho (j : Fin n) : ∀ᵐ x ∂boxFace l r k t, j ≠ k → x j ∈ Ioo (l j) (r j) := by
    by_cases h : j = k
    · exact .of_forall fun _ h' => False.elim (h' h)
    · have hm : ∀ᵐ v ∂update (side l r) k (Measure.dirac t) j, v ∈ Ioo (l j) (r j) := by
        rw [update_of_ne h, side]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [Measure.tendsto_eval_ae_ae.eventually hm] with x hx _
      exact hx
  unfold faceLaw
  filter_upwards [boxFace_ae_eq l r k t, ae_all_iff.mpr ho] with x hx hw
  exact ⟨fun j hj => (other_side_iff hs k j hx).mp (hw j hj), hx⟩

theorem faceLaw_on_cone (hs : ∀ i, 0 < s i) (k : Fin n) {t : ℝ} (_ht : t ≠ 0) :
    ∀ᵐ x ∂faceLaw s k t, x ∈ cone s k ∧ x k = t :=
  faceLaw_on_cone_all hs k t

/-- Tonelli for a product split in the requested coordinate. -/
private theorem split_coordinate {m : ℕ} (μ : Fin (m+1) → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (k : Fin (m+1)) {f : Point (m+1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi μ) = ∫⁻ t : ℝ, ∫⁻ y : Point m,
      f (k.insertNth t y) ∂Measure.pi (fun j => μ (k.succAbove j)) ∂μ k := by
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) μ k).symm _
  exact (hmp.lintegral_comp hf).symm.trans (lintegral_prod _ (hf.comp hmp.measurable).aemeasurable)

private theorem slice_face {m : ℕ} (l r : Point (m+1)) (k : Fin (m+1))
    (t : ℝ) {f : Point (m+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂boxFace l r k t) =
    ∫⁻ y in boxSet (fun j => l (k.succAbove j)) (fun j => r (k.succAbove j)),
      f (k.insertNth t y) := by
  have h := split_coordinate (update (side l r) k (Measure.dirac t)) k hf
  have hu : (fun j => update (side l r) k (Measure.dirac t) (k.succAbove j)) =
      (fun j => side l r (k.succAbove j)) := funext fun j => update_of_ne (k.succAbove_ne j) _ _
  rw [hu, update_self, lintegral_dirac] at h
  rw [boxSet_restrict]
  exact h

private theorem cone_slice_section {m : ℕ} {s : Point (m+1)}
    (hs : ∀ i, 0 < s i) (k : Fin (m+1)) (t : ℝ) (y : Point m) :
    (k.insertNth t y : Point (m+1)) ∈ cone s k ↔
      y ∈ boxSet (fun j => (-faceSize s k t) (k.succAbove j))
        (fun j => faceSize s k t (k.succAbove j)) := by
  have he (j : Fin (m+1)) := other_side_iff hs k j
    (show (k.insertNth t y : Point (m+1)) k = t from Fin.insertNth_apply_same ..)
  change (∀ j, j ≠ k → _) ↔ ∀ j, _
  rw [Fin.forall_iff_succAbove k]
  simp only [ne_eq, not_true_eq_false, false_implies, true_and, k.succAbove_ne,
    not_false_eq_true, forall_const, ← he, Fin.insertNth_apply_succAbove, mem_Ioo]

/-- Slice along the true dominant coordinate, leaving the exact physical
area on each face. No isotropic normalization, no exceptional-coordinate
convention, and no integrability hypothesis are needed. -/
theorem cone_slice (hs : ∀ i, 0 < s i) (k : Fin n)
    {f : Point n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in cone s k, f x) = ∫⁻ t, ∫⁻ x, f x ∂faceLaw s k t := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    have hm := cone_slice_measurable s k
    rw [← lintegral_indicator hm, show (volume : Measure (Point (m+1))) =
      Measure.pi (fun _ => (volume : Measure ℝ)) from rfl,
      split_coordinate _ k (hf.indicator hm)]
    apply lintegral_congr
    intro t
    rw [faceLaw, slice_face _ _ k t hf, ← lintegral_indicator (boxSet_measurable _ _)]
    apply lintegral_congr
    intro y
    by_cases h : k.insertNth t y ∈ cone s k
    · rw [indicator_of_mem h, indicator_of_mem ((cone_slice_section hs k t y).mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (cone_slice_section hs k t y).mpr h)]

end Teichmuller

