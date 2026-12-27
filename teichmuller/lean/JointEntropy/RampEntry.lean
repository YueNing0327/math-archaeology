import JointEntropy.RampRates
import JointEntropy.RampWidth
import JointEntropy.RampMarks

/-! Total entry charge for the first-layer projection. The incoming row is
charged at most t. After exchanging the two finite sums, the old rows cost
at most the total occupied width, again bounded by t. -/

open Set
open scoped Classical

namespace JointEntropy.Grid.Ramp
variable {m : ℕ} {f : Fin m → ℝ} {t : ℝ}

private theorem stack_expand (f : Fin m → ℝ) (h t : ℝ) (w : Fin m → ℝ) :
    thick f h t * (∑ j ∈ (stack f h).toFinset, w j) =
      ∑ j, (if h ≤ f j then thick f h t else 0) * w j := by
  rw [← Finset.sum_indicator_subset w (Finset.subset_univ (stack f h).toFinset),
    Set.coe_toFinset, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : h ≤ f j <;> simp [Set.indicator, stack, hj]

private theorem total_width (m : ℕ) (ht : 0 ≤ t) :
    ∑ j : Fin m, width j t ≤ t := by
  have hw := (len_bounds (univ : Set (Fin m)) ht).2
  simpa [len_sum] using hw

private theorem empty_entry (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) {i : Fin m}
    (hi : ¬ 0 < f i) {h : ℝ} (hh : h ∈ marks f) :
    thick f h t * entry f i h t = 0 := by
  by_cases hle : h ≤ f i
  · have hb := thick_bounds hf hh ht.le
    have hz := le_antisymm ((hb.2.trans (min_le_left _ _)).trans
      (hle.trans (le_of_not_gt hi))) hb.1
    rw [hz, zero_mul]
  · simp [entry, hle]

private theorem old_entry (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) :
    (∑ h ∈ marks f, thick f h t *
      ∑ j ∈ (stack f h).toFinset, width j t / min (f j) t) ≤ t := by
  simp_rw [stack_expand]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (total_width m ht.le)
  intro j _
  rw [← Finset.sum_mul, thick_sum hf ht.le j]
  by_cases hz : min (f j) t = 0
  · rw [hz, zero_mul]
    exact width_nonneg j t
  · exact (mul_div_cancel₀ _ hz).le

/-- The empty incoming row has no entry cost, even if zero is itself a mark.
Otherwise the entry bound is t for the new row and t for all old rows. -/
theorem entry_sum (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) (i : Fin m) :
    (∑ h ∈ marks f, thick f h t * entry f i h t) ≤ if 0 < f i then 2*t else 0 := by
  by_cases hi : 0 < f i
  · rw [ite_eq_left hi]
    have hm : 0 < min (f i) t := lt_min hi ht
    calc
      _ ≤ ∑ h ∈ marks f,
          ((if h ≤ f i then thick f h t else 0) * (t / min (f i) t) +
            thick f h t * ∑ j ∈ (stack f h).toFinset, width j t / min (f j) t) := by
        apply Finset.sum_le_sum
        intro h hh
        by_cases he : h ≤ f i
        · simp [entry, he, mul_add]
        · simp only [entry, ite_eq_right he, mul_zero, zero_mul, zero_add]
          exact mul_nonneg (thick_bounds hf hh ht.le).1
            (Finset.sum_nonneg fun j _ => div_nonneg (width_nonneg j t) (le_min (hf j) ht.le))
      _ ≤ 2*t := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, thick_sum hf ht.le i,
          mul_div_cancel₀ _ hm.ne', two_mul]
        exact add_le_add le_rfl (old_entry hf ht)
  · rw [ite_eq_right hi]
    exact (Finset.sum_eq_zero fun _ hh => empty_entry hf ht hi hh).le

end JointEntropy.Grid.Ramp
