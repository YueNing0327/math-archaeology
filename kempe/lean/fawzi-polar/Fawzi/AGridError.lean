import Fawzi.AGrid
import Fawzi.ASchur

/-! Entrywise cancellation and the uniform one-step error estimate in equation (9).
Both choices of the diagonal are treated together. -/

noncomputable section
namespace Fawzi.A
open Matrix Finset
variable {a : ℕ}

theorem gridIndex_lt (i j : Fin a) : gridIndex i j < a * a :=
  (finProdFinEquiv (i, j)).isLt

theorem gridIndex_mono_left (j : Fin a) {i k : Fin a} (h : i ≤ k) :
    gridIndex i j ≤ gridIndex k j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left a h) _

theorem gridIndex_mono_right (i : Fin a) {j l : Fin a} (h : j ≤ l) :
    gridIndex i j ≤ gridIndex i l :=
  Nat.add_le_add_right h _

theorem gridAt_abs_le {x η : ℝ} {A : Matrix (Fin a) (Fin a) ℝ} (hx : |x| ≤ η)
    (hA : ∀ p q, |A p q| ≤ η) (i j : Fin a) : |gridAt x A i j| ≤ η := by
  unfold gridAt
  generalize gridIndex i j = k
  cases k with
  | zero => exact hx
  | succ k =>
    rw [gridEntry]
    split
    · apply hA
    · simpa using (abs_nonneg x).trans hx

/-- Extra matches on a skew diagonal always use at least one later grid variable. -/
theorem gridLabel_later {i j k l : Fin a} (hd : gridLabel k j = gridLabel i l)
    (hl : l ≠ j) :
    gridIndex i j < gridIndex i l ∨ gridIndex i j < gridIndex k j := by
  have hd' := congrArg Fin.val hd
  simp only [gridLabel] at hd'
  rcases lt_or_gt_of_ne hl with h | h
  · right
    have hik : i.val < k.val := by omega
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hik (by omega : 0 < a)) _
  · left
    exact Nat.add_lt_add_right h _

theorem gridBC_apply (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (i j : Fin a) :
    (gridB x A * (gridC x A)ᵀ) i j =
      ∑ l, gridAt x A i l / √2 * gridC x A j (gridLabel i l) := by
  simp only [Matrix.mul_apply, transpose_apply, gridB, of_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem grid_abs_sum {f : Fin a → ℝ} {v : ℝ} (h : ∀ i, |f i| ≤ v) :
    |∑ i, f i| ≤ a * v := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => |f i|) v (fun i _ => h i)

private theorem grid_div_sqrt_bound (u : ℝ) : |u / √2| ≤ |u| := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))

theorem gridBC_error {x η M : ℝ} {A : Matrix (Fin a) (Fin a) ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hx : |x| ≤ η) (hA : ∀ p q, |A p q| ≤ η)
    (i j : Fin a)
    (htail : ∀ k, gridIndex i j < k → k ≤ a * a → |gridEntry x A k| ≤ M) :
    |(gridB x A * (gridC x A)ᵀ) i j - gridAt x A i j ^ 2 / 2| ≤
      a * (a * (η * M)) := by
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : gridAt x A i j ^ 2 / 2 =
      ∑ l, if l = j then gridAt x A i j ^ 2 / 2 else 0 := by simp
  rw [gridBC_apply, hterm, ← sum_sub_distrib]
  apply grid_abs_sum
  intro l
  by_cases hl : l = j
  · subst l
    rw [ite_eq_left rfl, gridC_apply, ← sq, div_pow, hsq, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hη hM)
  rw [ite_eq_right hl, sub_zero, gridC, of_apply, mul_sum]
  apply grid_abs_sum
  intro k
  by_cases hd : gridLabel k j = gridLabel i l
  · rw [ite_eq_left hd, abs_mul]
    rcases gridLabel_later hd hl with h | h
    · rw [mul_comm η]
      exact mul_le_mul
        ((grid_div_sqrt_bound _).trans (htail _ h (gridIndex_lt i l).le))
        ((grid_div_sqrt_bound _).trans (gridAt_abs_le hx hA k j)) (abs_nonneg _) hM
    · exact mul_le_mul
        ((grid_div_sqrt_bound _).trans (gridAt_abs_le hx hA i l))
        ((grid_div_sqrt_bound _).trans (htail _ h (gridIndex_lt k j).le)) (abs_nonneg _) hη
  · rw [ite_eq_right hd, mul_zero, abs_zero]
    exact mul_nonneg hη hM


/-- A coefficient of the discrepancy between the two sides of (9). -/
def gridCorrection (R : Matrix (Fin a) (Fin a) ℝ) (d : Fin a → ℝ) (i k : Fin a) : ℝ :=
  gridLower R d i k / √2 - R i k

theorem gridCorrection_zero (R : Matrix (Fin a) (Fin a) ℝ) (d : Fin a → ℝ)
    {i k : Fin a} (hk : k < i) : gridCorrection R d i k = 0 := by
  have hs : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [gridCorrection, gridLower, of_apply, ite_eq_right hk.ne', ite_eq_left hk,
    mul_div_cancel_left₀ _ hs, sub_self]

private theorem grid_correction_bound {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (R : Matrix (Fin a) (Fin a) ℝ) (d f : Fin a → ℝ) (i : Fin a)
    (hR : ∀ p q, |R p q| ≤ η) (hd : |d i| ≤ 2 * η)
    (hf : ∀ k, i ≤ k → |f k| ≤ M) :
    |∑ k, gridCorrection R d i k * f k| ≤ a * (3 * η * M) := by
  apply grid_abs_sum
  intro k
  by_cases hk : k < i
  · rw [gridCorrection_zero R d hk, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hη) hM
  have hL : |gridLower R d i k| ≤ 2 * η := by
    rw [gridLower, of_apply, ite_eq_right hk]
    split
    · exact hd
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) hη
  have hb : |gridCorrection R d i k| ≤ 3 * η := by
    unfold gridCorrection
    exact (abs_sub _ _).trans ((add_le_add ((grid_div_sqrt_bound _).trans hL) (hR i k)).trans
      (by linarith))
  rw [abs_mul]
  exact mul_le_mul hb (hf k (le_of_not_gt hk)) (abs_nonneg _) (mul_nonneg (by norm_num) hη)

theorem grid_cross_terms {integral : Bool} {x : ℝ} {R A T : Matrix (Fin a) (Fin a) ℝ}
    (hT : T.IsSymm)
    (heq : fromBlocks R A Aᵀ T + fromBlocks R A Aᵀ T * fromBlocks R A Aᵀ T =
      gridU integral x R A T * (gridU integral x R A T)ᵀ)
    (i j : Fin a) :
    A i j =
      (∑ k, gridCorrection R (gridDiagonalR integral R T) i k * A k j) +
      (∑ k, gridCorrection T (gridDiagonalT integral R T) j k * A i k) +
      (gridB x A * (gridC x A)ᵀ) i j := by
  unfold gridU at heq
  have hc := congrArg (fun D => D i j) (cross_equation_of_square heq)
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, of_apply] at hc
  simp only [gridCorrection, sub_mul, sum_sub_distrib, Matrix.mul_apply, transpose_apply]
  have hcR (k : Fin a) : gridLower R (gridDiagonalR integral R T) i k / √2 * A k j =
      gridLower R (gridDiagonalR integral R T) i k * (A k j / √2) := by ring
  have hcT (k : Fin a) : gridLower T (gridDiagonalT integral R T) j k / √2 * A i k =
      A i k / √2 * gridLower T (gridDiagonalT integral R T) j k := by ring
  have ht (k : Fin a) : T j k * A i k = A i k * T k j := by rw [hT.apply j k, mul_comm]
  simp_rw [hcR, hcT, ht]
  linarith

/-- Earlier terms cancel exactly; every other term besides the leading square
contains one chain variable strictly later than the input to this cell. -/
theorem grid_error {integral : Bool} {x : ℝ} {R A T : Matrix (Fin a) (Fin a) ℝ}
    (hT : T.IsSymm)
    (heq : fromBlocks R A Aᵀ T + fromBlocks R A Aᵀ T * fromBlocks R A Aᵀ T =
      gridU integral x R A T * (gridU integral x R A T)ᵀ)
    (i j : Fin a) {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hx : |x| ≤ η) (hR : ∀ p q, |R p q| ≤ η) (hA : ∀ p q, |A p q| ≤ η)
    (hT' : ∀ p q, |T p q| ≤ η)
    (htail : ∀ k, gridIndex i j < k → k ≤ a * a → |gridEntry x A k| ≤ M) :
    |A i j - gridAt x A i j ^ 2 / 2| ≤ ((a : ℝ)^2 + 6 * a) * η * M := by
  have hdR : |gridDiagonalR integral R T i| ≤ 2 * η := by
    unfold gridDiagonalR
    split
    · exact (grid_div_sqrt_bound _).trans ((abs_add_le _ _).trans
        ((add_le_add (hR i i) (hT' i i)).trans (by linarith)))
    · exact (hR i i).trans (by linarith)
  have hdT : |gridDiagonalT integral R T j| ≤ 2 * η := by
    unfold gridDiagonalT
    split
    · exact (grid_div_sqrt_bound _).trans ((abs_sub _ _).trans
        ((add_le_add (hR j j) (hT' j j)).trans (by linarith)))
    · exact (hT' j j).trans (by linarith)
  have hcol : ∀ k, i ≤ k → |A k j| ≤ M := by
    intro k hk
    rw [← gridEntry_next x A k j]
    exact htail _ (Nat.lt_succ_of_le (gridIndex_mono_left j hk)) (gridIndex_lt k j)
  have hrow : ∀ k, j ≤ k → |A i k| ≤ M := by
    intro k hk
    rw [← gridEntry_next x A i k]
    exact htail _ (Nat.lt_succ_of_le (gridIndex_mono_right i hk)) (gridIndex_lt i k)
  have h1 := grid_correction_bound hη hM R (gridDiagonalR integral R T)
    (fun k => A k j) i hR hdR hcol
  have h2 := grid_correction_bound hη hM T (gridDiagonalT integral R T)
    (fun k => A i k) j hT' hdT hrow
  have h3 := gridBC_error hη hM hx hA i j htail
  rw [grid_cross_terms hT heq i j, add_sub_assoc]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  exact le_of_eq (by ring)

end Fawzi.A
