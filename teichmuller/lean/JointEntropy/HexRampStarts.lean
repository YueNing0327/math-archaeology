import JointEntropy.HexRampPenalty
import JointEntropy.TransferDilate
import JointEntropy.RampMarks
import JointEntropy.RampWidth

/-! The actual .157 displacement scales with both the set and the
prefix. The incoming band is evaluated on this normalized section,
without a separate reserve hypothesis. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp (cut len len_sum len_bounds high marks mark_unique starts stack
  stack_eq floorAt width)

variable {m : ℕ} {t h : ℝ} {f : Fin m → ℝ}

section Dilation
variable {a : ℝ}

private theorem clipped_gap (ha : 0 < a) (A B : Set ℝ) :
    volume.real (dilation a A \ dilation a B) = a * volume.real (A \ B) :=
  dilate_volume ha (A \ B)

/-- The entire infimum scales, not just a chosen representative prefix. -/
private theorem clipped_height (ha : 0 < a) (A : Set ℝ) :
    height (0.157) (dilation a A) = a * height (0.157) A := by
  let F := fun B : Set ℝ => fun s : Ici (0:ℝ) =>
    Real.log 2 * volume.real (B \ Ioo 0 s.val) + (0.157) * volume.real (Ioo 0 s.val \ B)
  let e : Ici (0:ℝ) → Ici (0:ℝ) := fun s => ⟨a*s.val, mul_nonneg ha.le s.property⟩
  have honto : Surjective e := by
    intro s
    exact ⟨⟨s.val/a, div_nonneg s.property ha.le⟩, Subtype.ext (mul_div_cancel₀ _ ha.ne')⟩
  have he (s : Ici (0:ℝ)) : F (dilation a A) (e s) = a * F A s := by
    dsimp only [F,e]
    rw [← dilate_prefix ha, clipped_gap ha, clipped_gap ha]
    ring
  change (⨅ s, F (dilation a A) s) / (2*Real.log 2) =
    a * ((⨅ s, F A s) / (2*Real.log 2))
  rw [← honto.iInf_comp (F (dilation a A)), ← mul_div_assoc, Real.mul_iInf_of_nonneg ha.le]
  exact congrArg (fun t : ℝ => t / (2*Real.log 2)) (iInf_congr he)

end Dilation

private theorem price_at_entry {A : Set (Fin m)} (ht : 0 < t)
    (hl : 0 < len A t) : price A t t = 1 - quote A t := by
  let z := Real.log (len A t) - penalty A t / len A t - Real.log t
  have hp : 0 ≤ penalty A t := penalty_nonneg A t
  have hz : z ≤ 0 := sub_nonpos.mpr ((sub_le_self _ (div_nonneg hp hl.le)).trans
    (Real.log_le_log hl (len_bounds A ht.le).2))
  have hscale : Hex.verticalCost (dilation t⁻¹ (cut A t)) = -z := by
    have hl' : volume.real (cut A t) ≠ 0 := hl.ne'
    have ht' := inv_pos.mpr ht
    rw [Hex.verticalCost_eq, clipped_height ht', dilate_volume ht',
      mul_left_comm (2 * Real.log 2) (t⁻¹), mul_div_mul_left _ _ ht'.ne',
      Real.log_mul ht'.ne' hl', Real.log_inv]
    unfold z len penalty feeAt
    ring
  rw [price, min_self, quote, Six.unitCost, hscale]
  change Hex.price z = 1 - (-z + sixNegative (-z))
  rw [Hex.price, positivePrice, ite_eq_left hz]
  ring

private theorem band_entry (ht : 0 < t) (hs : stack f h = high f t) :
    band f h t = len (high f t) t - invoiceLine (high f t) t := by
  have he : band f h t = len (high f t) t * price (high f t) t t := by
    rw [band, hs, len_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ high f t
    · rw [indicator_of_mem hi, indicator_of_mem hi, price, price,
        min_eq_right (show t ≤ f i from (show t < f i from hi).le), min_self]
    · rw [indicator_of_notMem hi, indicator_of_notMem hi, zero_mul]
  rw [he, invoiceLine]
  rcases (len_bounds (high f t) ht.le).1.eq_or_lt with h0 | hl
  · simp [← h0]
  rw [price_at_entry ht hl]
  ring


/-- The initial intervals of the distinct height bands partition the
positive vertical range. Away from the marks, the sole entering stack
consists exactly of the columns strictly taller than t. -/
theorem starts_sum (hf : ∀ i, 0 ≤ f i) (ht : 0 < t) (hne : t ∉ marks f) :
    (∑ h ∈ marks f, starts f h t * band f h t) =
      len (high f t) t - invoiceLine (high f t) t := by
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
      exact band_entry ht hs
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

end JointEntropy.Grid.Six.Ramp
end
