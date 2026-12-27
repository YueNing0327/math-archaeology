import JointEntropy.NarrowRampDefs
import JointEntropy.LowSlope
import JointEntropy.NarrowScale
import JointEntropy.NarrowRampPenalty

/-! The incoming band in the first-layer projection. The clipped physical
length multiplies a quote on the *dilated* section. A section of length
zero contributes zero without taking the logarithm of a quotient. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  new_price slope_price price_jet band_sum band_jet starts_sum plane_jet net_jet
  penalty penalty_bounds penalty_nonneg penalty_mono

variable {m : ℕ} {P : Low.Tariff} {t h : ℝ} {f : Fin m → ℝ}

private theorem price_at_entry (_hr : Low.Reserve P) {A : Set (Fin m)} (ht : 0 < t)
    (hl : 0 < len A t) : price P A t t = 1 - quote P A t := by
  let z := Real.log (len A t) - penalty A t / len A t - Real.log t
  have hp : 0 ≤ penalty A t := penalty_nonneg A t
  have hz : z ≤ 0 := sub_nonpos.mpr ((sub_le_self _ (div_nonneg hp hl.le)).trans
    (Real.log_le_log hl (len_bounds A ht.le).2))
  have hscale : verticalCost (dilation t⁻¹ (cut A t)) = -z := by
    have hl' : volume.real (cut A t) ≠ 0 := hl.ne'
    have ht' := inv_pos.mpr ht
    rw [verticalCost_eq, Narrow.dilate_height ht', dilate_volume ht',
      mul_left_comm (2 * Real.log 2) (t⁻¹), mul_div_mul_left _ _ ht'.ne',
      Real.log_mul ht'.ne' hl', Real.log_inv]
    unfold z len penalty fee
    ring
  rw [price, min_self, quote, Narrow.unitCost, hscale]
  change Low.price P z = 1 - (-z + P.B (-z))
  rw [Low.price, positivePrice, ite_eq_left hz]
  ring

private theorem band_entry (hr : Low.Reserve P) (ht : 0 < t) (hs : stack f h = high f t) :
    band P f h t = len (high f t) t - invoiceLine P (high f t) t := by
  have he : band P f h t = len (high f t) t * price P (high f t) t t := by
    rw [band, hs, len_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ high f t
    · rw [indicator_of_mem hi, indicator_of_mem hi, price, price,
        min_eq_right (show t ≤ f i from (show t < f i from hi).le), min_self]
    · rw [indicator_of_notMem hi, indicator_of_notMem hi, zero_mul]
  rw [he, invoiceLine]
  rcases (len_bounds (high f t) ht.le).1.eq_or_lt with h0 | hl
  · simp [← h0]
  rw [price_at_entry hr ht hl]
  ring


/-- The initial intervals of the distinct height bands partition the
positive vertical range. Away from the marks, the sole entering stack
consists exactly of the columns strictly taller than t. -/
theorem starts_sum (hr : Low.Reserve P) (hf : ∀ i, 0 ≤ f i) (ht : 0 < t) (hne : t ∉ marks f) :
    (∑ h ∈ marks f, starts f h t * band P f h t) =
      len (high f t) t - invoiceLine P (high f t) t := by
  by_cases hcover : ∃ i, t ≤ f i
  · obtain ⟨h, ⟨hh, hx⟩, hu⟩ := mark_unique hf ht hcover
    have hs : stack f h = high f t := by
      rw [stack_eq hf hh hx]
      ext i
      change t ≤ f i ↔ t < f i
      have hne' : t ≠ f i := fun he => hne (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩)
      exact ⟨fun hle => lt_of_le_of_ne hle hne', fun hlt => hlt.le⟩
    rw [Finset.sum_eq_single_of_mem h hh]
    · rw [starts, ite_eq_left hx, one_mul]
      exact band_entry hr ht hs
    · intro k hk hkh
      have hk' : t ∉ Ioc (floorAt f k) k := fun hy => hkh (hu k ⟨hk, hy⟩)
      rw [starts, ite_eq_right hk', zero_mul]
  · have he : high f t = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun i hi => hcover ⟨i, (show t < f i from hi).le⟩)
    have hz : len (high f t) t = 0 := by simp [len_sum, he]
    rw [invoiceLine, hz, zero_mul, sub_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    have hk' : t ∉ Ioc (floorAt f (f i)) (f i) := fun h => hcover ⟨i, h.2⟩
    rw [starts, ite_eq_right hk', zero_mul]

end JointEntropy.Grid.Narrow.Ramp
end
