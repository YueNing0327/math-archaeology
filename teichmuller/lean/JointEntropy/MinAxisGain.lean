import JointEntropy.MinAxisDefs
import JointEntropy.MinAxisRank

/-! min-coordinate.md §1. The occupied cells of each i-line share the
same numerator. After averaging in i their common denominator cancels,
so the total gain is precisely the position charge on the projection. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.MinAxis
variable {d m n : ℕ}

private theorem rank_sum [NeZero m] (D : Set (Cell d m)) (j : Fin d) :
    Site.position D j = weightSum (fun x => rank (line D j x) (x j)) D := by
  let f (x : Cell d m) := rank (line D j x) (x j)
  have he (x : Cell d m) : (∑ t, D.indicator f (update x j t)) =
      ∑ t ∈ (line D j x).toFinset, rank (line D j x) t := by
    have h (t : Fin m) : D.indicator f (update x j t) =
        (line D j x).indicator (rank (line D j x)) t := by
      simp only [indicator_apply, f, line_update, update_self]
      rfl
    simp_rw [h]
    simpa only [Set.coe_toFinset] using
      Finset.sum_indicator_subset (rank (line D j x)) (Finset.subset_univ (line D j x).toFinset)
  rw [Site.position]
  simp_rw [rank_formula, ← he]
  rw [← Finset.sum_div, sum_update, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
  rfl

theorem gain_insert (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell d m) (t : Fin m) :
    gain A i (i.succAbove j) (i.insertNth t x) =
      rank (line (foot A i) j x) (x j) / frac (slices A i x) := by
  have hl (y : Cell d m) : line A i (i.insertNth t y) = slices A i y := by
    ext a
    simp only [line, slices, Fin.update_insertNth]
  have hr : rangeAt A i (i.succAbove j) (i.insertNth t x) = line (foot A i) j x := by
    ext a
    change nz (line A i (update (i.insertNth t x) (i.succAbove j) a)) ↔
      0 < volume.real (strip (slices A i (update x j a)))
    rw [nz, ← Fin.insertNth_update, hl, strip_volume]
  rw [gain, hr, Fin.insertNth_apply_succAbove, hl]

theorem gain_sum {d m : ℕ} [NeZero d] [NeZero m]
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    Site.position (foot A i) j = weightSum (gain A i (i.succAbove j)) A / m := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  let g := gain A i (i.succAbove j)
  rw [rank_sum, weightSum, weightSum, ← e.sum_comp (A.indicator g),
    Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  let R := rank (line (foot A i) j x) (x j)
  let L := frac (slices A i x)
  have hs : (∑ t, A.indicator g (i.insertNth t x)) = ((slices A i x).ncard:ℝ) * (R/L) := by
    have he (t : Fin m) : A.indicator g (i.insertNth t x) =
        (slices A i x).indicator (fun _ => R/L) t := by
      simp only [indicator_apply, g, gain_insert]
      rfl
    simp_rw [he]
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => R/L) (Finset.subset_univ (slices A i x).toFinset)
  have hmem : x ∈ foot A i ↔ 0 < L := by
    change 0 < volume.real (strip (slices A i x)) ↔ _
    rw [strip_volume]
  change _ = (∑ t, A.indicator g (i.insertNth t x))/(m:ℝ)
  rw [hs, ← div_mul_eq_mul_div]
  change _ = L*(R/L)
  by_cases hx : x ∈ foot A i
  · rw [indicator_of_mem hx, mul_div_cancel₀ _ (hmem.mp hx).ne']
  · have hz : L = 0 := le_antisymm (not_lt.mp (mt hmem.mpr hx)) (frac_mem _).1
    rw [indicator_of_notMem hx, hz, zero_mul]

private theorem line_pos {A : Set (Cell n m)} {a : Cell n m}
    (ha : a ∈ A) (i : Fin n) : 0 < frac (line A i a) := by
  have hi : a i ∈ line A i a := by simpa [line] using ha
  exact div_pos (Nat.cast_pos.mpr ((ncard_pos (line A i a).toFinite).mpr ⟨_,hi⟩))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (a i).isLt))

variable {A : Set (Cell n m)} {a : Cell n m} {i j k : Fin n}

/-- The projected line contains the actual one through a. The rank
also counts any missing lower cells. -/
theorem gain_ge (ha : a ∈ A) (_hi : i ≠ j) :
    frac (line A j a)/frac (line A i a) ≤ gain A i j a := by
  have hsub : line A j a ⊆ rangeAt A i j a :=
    fun _ ht => line_pos (A := A) (a := update a j _) ht i
  have : NeZero m := ⟨(Nat.zero_lt_of_lt (a i).isLt).ne'⟩
  have hu : frac (line A j a) ≤ frac (rangeAt A i j a) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (hu.trans (rank_ge _ _)) (line_pos ha i).le

theorem excess_nonneg (ha : a ∈ A) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    0 ≤ excess A i j k a := by
  have hlog {u v : Fin n} (huv : u ≠ v) :
      Real.log (frac (line A v a)) - Real.log (frac (line A u a)) ≤ gain A u v a - 1 := by
    rw [← Real.log_div (line_pos ha v).ne' (line_pos ha u).ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (line_pos ha v) (line_pos ha u))).trans
      (sub_le_sub (gain_ge ha huv) le_rfl)
  unfold excess
  linarith only [hlog hij, hlog hjk, hlog hki]

end JointEntropy.Grid.MinAxis
