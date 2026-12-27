import JointEntropy.FaceDefs
import JointEntropy.LongTop
import JointEntropy.LongSide
import JointEntropy.Pole
import JointEntropy.FaceFormula
import JointEntropy.DerivativeUnique

/-! All translated boxes for the long cycle. Passing to log widths cancels
the first-order terms exactly, without a compactness or aspect-ratio bound. -/

open MeasureTheory Finset
namespace Teichmuller

variable {n : ℕ} [NeZero n] {p c : ℝ}

/-- The monodromy of the widths is trivial around the entire directed cycle. -/
theorem log_widths_cycle {d : Point n} (hd : ∀ i, 0 < d i) :
    (∑ i, Real.log (d (i+1) / d i)) = 0 := by
  have ht (i : Fin n) := Real.log_div (hd (i+1)).ne' (hd i).ne'
  simp_rw [ht]
  rw [sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => Real.log (d i))

private theorem long_constant_sum (p c : ℝ) :
    (∑ i : Fin n, if i = 0 then poleMean p c 1 else edgeRate p c) = baseRate n p c := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin n)), ite_eq_left rfl]
  have hs : (∑ i ∈ univ.erase (0 : Fin n), if i = 0 then poleMean p c 1 else edgeRate p c) =
      ∑ _i ∈ univ.erase (0 : Fin n), edgeRate p c :=
    sum_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
  rw [hs, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (NeZero.one_le : 1 ≤ n), Nat.cast_one]
  rfl

/-- The supporting lower bound for the first face average and the
ordinary side quotients meet at all widths equal. -/
theorem long_ratio_lower (hp : 1 < p) (hc : 0 < c) {d : Point n} (hd : ∀ i, 0 < d i) :
    baseRate n p c ≤ ∑ i : Fin n, if i = 0 then poleMean p c (d 1 / d 0)
      else edgeRate p c * (d (i+1) / d i) := by
  calc
    _ = ∑ i : Fin n, ((if i = 0 then poleMean p c 1 else edgeRate p c) +
          edgeRate p c * Real.log (d (i+1) / d i)) := by
        rw [sum_add_distrib, long_constant_sum, ← mul_sum, log_widths_cycle hd, mul_zero, add_zero]
    _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        by_cases h : i = 0
        · subst i
          simpa only [ite_true, zero_add] using
            pole_log_support hp hc (div_pos (hd (1 : Fin n)) (hd 0))
        rw [ite_eq_right h, ite_eq_right h]
        linarith only [mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hd (i+1)) (hd i))) (edgeRate_pos hp hc).le]

/-- Sum over the two face charges of each direction at the centered cube. -/
theorem long_unit (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) :
    (∑ i, rowCharge (longTable n p c) p (-1) 1 i) = baseRate n p c := by
  have h : ∀ i, (-1 : Point n) i < (1 : Point n) i := by intro i; norm_num
  rw [← long_constant_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    exact long_top_unit hn hp hc
  rw [ite_eq_right hi, long_side_center hn hp hc h hi (by simp)]
  norm_num

/-- The optimal value is attained. No positivity convention for the
vanishing entries of the sparse table is needed. -/
theorem long_unit_cost (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) :
    cost (longTable n p c) p (boxRegion (-1) 1 (fun _ => by norm_num)) =
      ENNReal.ofReal (baseRate n p c) := by
  rw [box_cost (longTable_nonneg hn hp hc) hp.le, long_unit hn hp hc]

/-- All translated, nonsymmetric and arbitrarily eccentric boxes, including
representatives differing by a null set. -/
theorem long_box_lower (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (B : Region n) (hb : IsBox B) :
    ENNReal.ofReal (baseRate n p c) ≤ cost (longTable n p c) p B := by
  obtain ⟨l, u, h, hB⟩ := hb
  rw [cost_congr (C := boxRegion l u h) _ _ hB, box_cost (longTable_nonneg hn hp hc) hp.le]
  refine ENNReal.ofReal_le_ofReal ((long_ratio_lower hp hc
    (d := fun i => u i - l i) (fun i => sub_pos.mpr (h i))).trans ?_)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    exact long_top_lower hn hp hc h
  rw [ite_eq_right hi]
  exact long_side_lower hn hp hc h hi

end Teichmuller

