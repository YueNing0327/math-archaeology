import JointEntropy.RampRates
import JointEntropy.RampWidth
import JointEntropy.RampMarks

/-! The lowering term of the old columns is exactly the clipped width
of those columns whose heights are still growing. -/
open Set
open scoped Classical
namespace JointEntropy.Grid.Ramp

variable {m : ℕ} {f : Fin m → ℝ} {t : ℝ}

theorem len_toFinset (A : Set (Fin m)) (t : ℝ) :
    len A t = ∑ i ∈ A.toFinset, width i t := by
  rw [len_sum]
  simpa only [Set.coe_toFinset] using
    Finset.sum_indicator_subset (fun j => width j t) (Finset.subset_univ A.toFinset)

/-- Swap the order of the height levels and cells before canceling t. -/
theorem stack_sum_swap (f : Fin m → ℝ) (t : ℝ) (g : Fin m → ℝ) :
    (∑ h ∈ marks f, thick f h t * ∑ i ∈ (stack f h).toFinset, g i) =
      ∑ i, (∑ h ∈ marks f, if h ≤ f i then thick f h t else 0) * g i := by
  have he (h : ℝ) : (stack f h).toFinset = Finset.univ.filter (fun i => h ≤ f i) := by
    ext i
    rw [Set.mem_toFinset, Finset.mem_filter]
    exact ⟨fun hi => ⟨Finset.mem_univ _,hi⟩, fun hi => hi.2⟩
  simp_rw [he, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul]
  exact Finset.sum_comm

theorem lowering_sum (hf : ∀ i, 0 ≤ f i) (ht : 0 < t) :
    (∑ h ∈ marks f, thick f h t * lowering f h t) = len (high f t) t := by
  unfold lowering
  rw [stack_sum_swap, len_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thick_sum hf ht.le i]
  by_cases hi : t < f i
  · rw [ite_eq_left hi, min_eq_right hi.le, mul_div_cancel₀ _ ht.ne',
      indicator_of_mem (show i ∈ high f t from hi)]
  · rw [ite_eq_right hi, mul_zero, indicator_of_notMem (show i ∉ high f t from hi)]

end JointEntropy.Grid.Ramp

