import JointEntropy.LinearDefs
import JointEntropy.Width
import JointEntropy.AbsMoment

/-! Project an open level set onto all coordinates except i. In each
remaining ij-plane, the j-section length is bounded by this projection's
length; the lower bound uses only its one-dimensional first moment. -/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

theorem split_nonneg_axis {n : ℕ} (i : Fin (n+1)) {f : Point (n+1) → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun y : Point n => ∫⁻ r : ℝ, f (i.insertNth r y)) ∧
    (∫⁻ x, f x) = ∫⁻ y : Point n, ∫⁻ r : ℝ, f (i.insertNth r y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have h : Measurable (uncurry (fun r : ℝ => fun y : Point n => f (i.insertNth r y))) :=
    hf.comp hmp.measurable
  exact ⟨h.lintegral_prod_left, (hmp.lintegral_comp hf).symm.trans
    (lintegral_prod_symm _ h.aemeasurable)⟩

private theorem split_nonneg_plane {n : ℕ} (i : Fin (n+2)) (k : Fin (n+1))
    {f : Point (n+2) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ z : Point n, ∫⁻ y : ℝ, ∫⁻ r : ℝ, f (i.insertNth r (k.insertNth y z)) :=
  (split_nonneg_axis i hf).2.trans (split_nonneg_axis k (split_nonneg_axis i hf).1).2

theorem cancel_row_length {A : Set ℝ} (hfin : volume A ≠ ∞) (hpos : 0 < volume.real A) {m : ℝ} (hm : 0 ≤ m) :
    (∫⁻ _ in A, ENNReal.ofReal (m / volume.real A)) = ENNReal.ofReal m := by
  rw [setLIntegral_const]
  have he : ENNReal.ofReal (volume.real A) = volume A := ENNReal.ofReal_toReal hfin
  calc
    _ = ENNReal.ofReal (m / volume.real A * volume.real A) := by
      rw [ENNReal.ofReal_mul (div_nonneg hm hpos.le), he]
    _ = _ := by rw [div_mul_cancel₀ _ hpos.ne']

variable {n : ℕ} {u : Point n → ℝ} {i j : Fin n} {t : ℝ}

/-- Compare the two integrals on a plane obtained by fixing all
coordinates other than i and j. G r y is the point with xᵢ=r, xⱼ=y. -/
private theorem compare_plane (hij : i ≠ j) (ho : IsOpen {x | t < u x})
    (hb : Bornology.IsBounded {x | t < u x})
    (G : ℝ → ℝ → Point n)
    (h₁ : ∀ r y q, update (G r y) i q = G q y)
    (h₂ : ∀ r y q, update (G r y) j q = G r q)
    (h₃ : ∀ r y, G r y j = y) :
    (∫⁻ y, ∫⁻ r, chargeAt u i j t (G r y)) ≤
      ∫⁻ y, ∫⁻ r, projectedAt u i j t (G r y) := by
  classical
  let A (y : ℝ) := {r : ℝ | t < u (G r y)}
  let B := {y : ℝ | ∃ r, t < u (G r y)}
  have hmA (y : ℝ) : MeasurableSet (A y) := by
    have h := (ho.preimage (continuous_const (y := G 0 y) |>.update i continuous_id')).measurableSet
    simpa only [preimage, mem_ofPred_eq, h₁] using h
  have hmB : MeasurableSet B := by
    have hB : B = ⋃ r : ℝ, {y : ℝ | t < u (G r y)} := by ext; simp [B]
    rw [hB]
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro r
    have h := ho.preimage (continuous_const (y := G r 0) |>.update j continuous_id')
    simpa only [preimage, mem_ofPred_eq, h₂] using h
  have hbB : Bornology.IsBounded B := by
    have hc := hb.isCompact_closure.image (continuous_apply j)
    refine hc.isBounded.subset ?_
    rintro y ⟨r, hr⟩
    exact ⟨G r y, subset_closure hr, h₃ r y⟩
  have hfin (y : ℝ) : volume (A y) ≠ ∞ := by
    simpa only [A, mem_ofPred_eq, h₁] using openWidth_finite hb i (G 0 y)
  have hi (r y : ℝ) : widthAt u i t (G r y) = volume.real (A y) := by
    simp only [widthAt, A, h₁]
  have hj (r y : ℝ) : widthAt u j t (G r y) ≤ volume.real B := by
    simp only [widthAt, h₂]
    exact measureReal_mono (fun _ ht => ⟨r, ht⟩) hbB.measure_lt_top.ne
  have hpos (y : ℝ) (hy : y ∈ B) : 0 < volume.real (A y) := by
    obtain ⟨r, hr⟩ := hy
    rw [← hi r y]
    exact openWidth_pos ho hb i hr
  have hcharge (y : ℝ) :
      (∫⁻ r, chargeAt u i j t (G r y)) ≤
        B.indicator (fun _ => ENNReal.ofReal (volume.real B / 2)) y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, ← cancel_row_length (hfin y) (hpos y hy)
        (div_nonneg measureReal_nonneg (by norm_num : (0:ℝ) ≤ 2)), ← lintegral_indicator (hmA y)]
      apply lintegral_mono
      intro r
      by_cases hr : t < u (G r y)
      · change chargeAt u i j t (G r y) ≤ _
        simp only [indicator_of_mem (show r ∈ A y from hr), chargeAt, ite_eq_left hr, ite_eq_right hij,
          hi, div_div]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hj r y)
          (mul_nonneg (by norm_num) (hpos y hy).le))
      · simp [chargeAt, hr, indicator_of_notMem (show r ∉ A y from hr)]
    · have hz (r : ℝ) : ¬ t < u (G r y) := fun h => hy ⟨r, h⟩
      simp [chargeAt, hz]
  have hproject (y : ℝ) :
      B.indicator (fun x => ENNReal.ofReal (2 * |x|)) y ≤
        ∫⁻ r, projectedAt u i j t (G r y) := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, ← cancel_row_length (hfin y) (hpos y hy)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg y)), ← lintegral_indicator (hmA y)]
      apply lintegral_mono
      intro r
      simp only [indicator_apply, A, mem_ofPred_eq, projectedAt, h₃, hi]
      exact le_rfl
    · simp [hy]
  refine le_trans (lintegral_mono hcharge) (le_trans ?_ (lintegral_mono hproject))
  rw [lintegral_indicator hmB, lintegral_indicator hmB, setLIntegral_const]
  have hz : ENNReal.ofReal (volume.real B) = volume B :=
    ENNReal.ofReal_toReal hbB.measure_lt_top.ne
  have h := lower_abs_moment hmB hbB
  rw [ENNReal.ofReal_mul measureReal_nonneg, hz, mul_comm] at h
  exact h

/-- Matrix-balance §2, off the diagonal: every bounded open superlevel
satisfies the geometric comparison independently of its boundary. -/
theorem chargeAt_le_projectedAt (hij : i ≠ j) (ho : IsOpen {x | t < u x})
    (hb : Bornology.IsBounded {x | t < u x}) :
    (∫⁻ x, chargeAt u i j t x) ≤ ∫⁻ x, projectedAt u i j t x := by
  have hm (a : Fin n) : Measurable (widthAt u a t) := openWidth_measurable ho a
  have hc : Measurable (chargeAt u i j t) := by
    unfold chargeAt
    simp only [ite_eq_right hij]
    exact Measurable.ite ho.measurableSet
      ((hm j).div (measurable_const.mul (hm i))).ennreal_ofReal measurable_const
  have hj : Measurable (fun x : Point n => |x j|) := (continuous_apply j).abs.measurable
  have hp : Measurable (projectedAt u i j t) :=
    Measurable.ite ho.measurableSet
      ((measurable_const.mul hj).div (hm i)).ennreal_ofReal measurable_const
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    cases n with
    | zero => exact k.elim0
    | succ n =>
      rw [split_nonneg_plane i k hc, split_nonneg_plane i k hp]
      apply lintegral_mono
      intro z
      refine compare_plane hij ho hb
        (fun r y => i.insertNth r (k.insertNth y z)) ?_ ?_ ?_
      · intro r y q
        rw [Fin.update_insertNth]
      · intro r y q
        rw [← Fin.insertNth_update, Fin.update_insertNth]
      · intro r y
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]

end Teichmuller
