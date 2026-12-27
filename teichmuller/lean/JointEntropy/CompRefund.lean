import JointEntropy.CompDefs
import JointEntropy.CompAxis
import JointEntropy.CompPhi
import JointEntropy.CompDelta

/-! The compensation cost varies continuously along each admissible
line of inclusions. The zero-length endpoint is dealt with before taking
derivatives. Arbitrary changes of sets are compared through their union. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Comp

variable {l d a t : ℝ}

/-- A simultaneous change of length and fee has the certified marginal
cost `edge`. The derivative is taken only at a nonempty section. -/
theorem refund_deriv (hl : 0 < l+t) (hr : ratio l d a t ∈ Icc 0 (Real.log 2)) :
    HasDerivAt (fun x => refund (l+x) (d+a*x)) (edge a (ratio l d a t)) t := by
  have h := ((hasDerivAt_id' t).const_add l).mul
    ((phi_deriv hr).comp t (ratio_deriv hl))
  convert h using 1
  · rfl
  · simp only [edge, Function.comp_apply]
    field_simp

theorem refund_change (hl : 0 ≤ l) (h0 : Valid l d) (ha : Step a)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+a*t)) :
    (upper-midIn)*t ≤ refund (l+t) (d+a*t) - refund l d ∧
      refund (l+t) (d+a*t) - refund l d ≤ upper*t := by
  rcases ht.eq_or_lt with h | ht
  · simp [← h]
  rcases hl.eq_or_lt with h | hl
  · subst l
    have hd : d = 0 := le_antisymm (by simpa using h0.2) h0.1
    subst d
    have hu := hv.ratio (by simpa)
    rw [zero_add, zero_add, mul_div_cancel_right₀ _ ht.ne'] at hu
    obtain ⟨hlo, hhi⟩ := edge_bounds hu ha
    simp only [edge, sub_self, zero_mul, add_zero] at hlo hhi
    simp only [refund, zero_add, mul_div_cancel_right₀ _ ht.ne', zero_mul, sub_zero]
    rw [mul_comm t]
    exact ⟨mul_le_mul_of_nonneg_right hlo ht.le, mul_le_mul_of_nonneg_right hhi ht.le⟩
  have hpath (s : ℝ) (hs : s ∈ Icc 0 t) : ratio l d a s ∈ Icc (0:ℝ) (Real.log 2) :=
    (h0.mix hv hs).ratio (add_pos_of_pos_of_nonneg hl hs.1)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :=
    refund_deriv (add_pos_of_pos_of_nonneg hl hs.1) (hpath s hs)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => refund (l+x) (d+a*x)) (fun x => edge a (ratio l d a x)) ht
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hb := edge_bounds (hpath s (Ioo_subset_Icc_self hs)) ha
  simp only [mul_zero, add_zero, sub_zero] at he
  rw [he] at hb
  exact ⟨(le_div_iff₀ ht).mp hb.1, (div_le_iff₀ ht).mp hb.2⟩

variable {A B : Set ℝ}

theorem cost_inclusion (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfb : volume B ≠ ⊤) (hab : A ⊆ B) :
    (upper-midIn)*(volume.real B - volume.real A) ≤ cost B - cost A ∧
      cost B - cost A ≤ upper*(volume.real B - volume.real A) := by
  obtain ⟨a, ha, he⟩ := delta_step hA hB hfb hab
  have hv : Valid (volume.real A + (volume.real B - volume.real A))
      (delta A + a*(volume.real B - volume.real A)) := by
    rw [← he, add_sub_cancel]
    exact delta_valid hB hfb
  have h := refund_change measureReal_nonneg
    (delta_valid hA (measure_ne_top_of_subset hab hfb)) ha
    (sub_nonneg.mpr (measureReal_mono hab hfb)) hv
  rw [← he, add_sub_cancel] at h
  exact h

/-- An arbitrary pair first grows to its union from each side. The
common linear part cancels at equal area; only the deleted set is taxed. -/
theorem cost_change (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤) :
    cost B - cost A ≤ upper*(volume.real B-volume.real A) +
      midIn * volume.real (A \ B) := by
  have hu := hA.union hB
  have hf : volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfa, hfb⟩) (measure_union_le _ _)
  have hlo := (cost_inclusion hB hu hf subset_union_right).1
  have hhi := (cost_inclusion hA hu hf subset_union_left).2
  rw [measureReal_sdiff' hB hfa hfb]
  linarith only [hlo, hhi]

end JointEntropy.Comp

