import JointEntropy.HexRampDefs
import JointEntropy.RampWidth
import JointEntropy.RampMarks

/-! Six-dimensional entry charges. In the charge to an old cell j,
only the bands that have entered both j and the incoming cell i occur.
Their total thickness exactly matches the clipped denominator. -/

open Set
open scoped Classical
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp (stack thick width len_bounds len_sum marks thick_bounds
  thick_sum width_nonneg)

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

private theorem common_thickness (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) (i j : Fin m) :
    (∑ h ∈ marks f, if h ≤ min (f j) (f i) then thick f h t else 0) =
      min (min (f j) t) (min (f i) t) := by
  rcases le_total (f j) (f i) with h|h
  · rw [min_eq_left h, min_eq_left (min_le_min h le_rfl)]
    exact thick_sum hf ht.le j
  · rw [min_eq_right h, min_eq_right (min_le_min h le_rfl)]
    exact thick_sum hf ht.le i

private theorem old_entry (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) (i : Fin m) :
    (∑ h ∈ marks f, ∑ j, (if h ≤ min (f j) (f i) then thick f h t else 0) *
      (width j t / min (min (f j) t) (min (f i) t))) ≤ t := by
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (total_width m ht.le)
  intro j _
  rw [← Finset.sum_mul, common_thickness hf ht i j]
  by_cases hz : min (min (f j) t) (min (f i) t) = 0
  · rw [hz, zero_mul]
    exact width_nonneg j t
  · exact (mul_div_cancel₀ _ hz).le

/-- Empty incoming rows cost zero. Otherwise the new charge costs t,
and old charges cost at most the total occupied width, bounded by t. -/
theorem entry_sum (hf : ∀ j, 0 ≤ f j) (ht : 0 < t) (i : Fin m) :
    (∑ h ∈ marks f, thick f h t * entry f i h t) ≤ if 0 < f i then 2*t else 0 := by
  by_cases hi : 0 < f i
  · rw [ite_eq_left hi]
    have hm : 0 < min (f i) t := lt_min hi ht
    calc
      _ = ∑ h ∈ marks f,
          ((if h ≤ f i then thick f h t else 0) * (t / min (f i) t) +
            ∑ j, (if h ≤ min (f j) (f i) then thick f h t else 0) *
              (width j t / min (min (f j) t) (min (f i) t))) := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases he : h ≤ f i
        · simp [entry, he, mul_add, stack_expand, le_min_iff]
        · simp [entry, he, le_min_iff]
      _ ≤ 2*t := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, thick_sum hf ht.le i,
          mul_div_cancel₀ _ hm.ne', two_mul]
        exact add_le_add le_rfl (old_entry hf ht i)
  · rw [ite_eq_right hi]
    exact (Finset.sum_eq_zero fun _ hh => empty_entry hf ht hi hh).le

end JointEntropy.Grid.Six.Ramp
