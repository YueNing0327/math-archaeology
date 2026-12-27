import Fawzi.APencilDefs

/-! The two coefficient arrays of (14) really are integral with the stated bound.
The proof uses the actual affine pencil, including the exterior square root. -/

noncomputable section
namespace Fawzi.A
open Matrix Finset
variable {a : ℕ}

private def Digit (u : ℝ) : Prop := u = 0 ∨ u = 1
private def Small (b : ℕ) (u : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = u ∧ |z| ≤ b

private theorem small_zero (b : ℕ) : Small b 0 :=
  ⟨0, Int.cast_zero, by simp⟩

private theorem small_bit {u : ℝ} (hu : Digit u) : Small 1 u := by
  rcases hu with h | h
  · rw [h]; exact small_zero _
  · rw [h]; exact ⟨1, Int.cast_one, by simp⟩

private theorem small_relax {u : ℝ} {b c : ℕ} (hu : Small b u) (h : b ≤ c) :
    Small c u := by
  obtain ⟨z, hz, hb⟩ := hu
  exact ⟨z, hz, hb.trans (by exact_mod_cast h)⟩

private theorem small_add {u v : ℝ} {b c : ℕ} (hu : Small b u) (hv : Small c v) :
    Small (b + c) (u + v) := by
  obtain ⟨z, rfl, hz⟩ := hu
  obtain ⟨w, rfl, hw⟩ := hv
  exact ⟨z + w, Int.cast_add _ _, (abs_add_le _ _).trans (by rw [Int.natCast_add]; exact add_le_add hz hw)⟩

private theorem small_sub {u v : ℝ} {b c : ℕ} (hu : Small b u) (hv : Small c v) :
    Small (b + c) (u - v) := by
  obtain ⟨z, rfl, hz⟩ := hu
  obtain ⟨w, rfl, hw⟩ := hv
  exact ⟨z - w, Int.cast_sub _ _, (abs_sub _ _).trans (by rw [Int.natCast_add]; exact add_le_add hz hw)⟩

private theorem small_double {u : ℝ} (hu : Digit u) : Small 2 (2 * u) := by
  rw [two_mul]
  exact small_add (small_bit hu) (small_bit hu)

private theorem small_half {u : ℝ} (hu : Digit u) : Small 2 (√2 * (u / √2)) := by
  rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  exact small_relax (small_bit hu) (by decide)

private theorem bits_gridAt {x : ℝ} {A : Matrix (Fin a) (Fin a) ℝ}
    (hx : Digit x) (hA : ∀ i j, Digit (A i j)) (i j : Fin a) :
    Digit (gridAt x A i j) := by
  unfold gridAt
  generalize gridIndex i j = k
  cases k with
  | zero => exact hx
  | succ k =>
    rw [gridEntry]
    split
    · apply hA
    · exact Or.inl rfl

private theorem small_B {x : ℝ} {A : Matrix (Fin a) (Fin a) ℝ}
    (hx : Digit x) (hA : ∀ i j, Digit (A i j)) (i : Fin a) (d : Fin (2 * a - 1)) :
    Small 2 (√2 * gridB x A i d) := by
  by_cases h : ∃ j, gridLabel i j = d
  · obtain ⟨j, rfl⟩ := h
    rw [gridB_apply]
    exact small_half (bits_gridAt hx hA i j)
  · have hn (j) : gridLabel i j ≠ d := fun he => h ⟨j, he⟩
    simpa [gridB, hn] using small_zero 2

private theorem small_C {x : ℝ} {A : Matrix (Fin a) (Fin a) ℝ}
    (hx : Digit x) (hA : ∀ i j, Digit (A i j)) (j : Fin a) (d : Fin (2 * a - 1)) :
    Small 2 (√2 * gridC x A j d) := by
  by_cases h : ∃ i, gridLabel i j = d
  · obtain ⟨i, rfl⟩ := h
    rw [gridC_apply]
    exact small_half (bits_gridAt hx hA i j)
  · have hn (i) : gridLabel i j ≠ d := fun he => h ⟨i, he⟩
    simpa [gridC, hn] using small_zero 2

private theorem small_lower {R : Matrix (Fin a) (Fin a) ℝ} {d : Fin a → ℝ}
    (hR : ∀ i j, Digit (R i j)) (hd : ∀ i, Small 2 (√2 * d i)) (i j : Fin a) :
    Small 2 (√2 * gridLower R d i j) := by
  rw [gridLower, of_apply]
  split
  · exact hd i
  split
  · rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    exact small_double (hR i j)
  · rw [mul_zero]
    exact small_zero _

private theorem small_U {x : ℝ} {R A T : Matrix (Fin a) (Fin a) ℝ}
    (hx : Digit x) (hR : ∀ i j, Digit (R i j)) (hA : ∀ i j, Digit (A i j))
    (hT : ∀ i j, Digit (T i j)) (i : LeftIdx a) (j : RightIdx a) :
    Small 2 (√2 * gridU true x R A T i j) := by
  have hs : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdR (k : Fin a) : Small 2 (√2 * gridDiagonalR true R T k) := by
    simp only [gridDiagonalR, ite_true, mul_div_cancel₀ _ hs]
    exact small_add (small_bit (hR k k)) (small_bit (hT k k))
  have hdT (k : Fin a) : Small 2 (√2 * gridDiagonalT true R T k) := by
    simp only [gridDiagonalT, ite_true, mul_div_cancel₀ _ hs]
    exact small_sub (small_bit (hR k k)) (small_bit (hT k k))
  rcases i with i | i <;> rcases j with (j | j) | j
  · exact small_lower hR hdR i j
  · exact small_half (hA i j)
  · exact small_B hx hA i j
  · exact small_half (hA j i)
  · exact small_lower hT hdT i j
  · exact small_C hx hA i j

private theorem small_X {x : ℝ} {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hx : Digit x) (hY : ∀ i j, Digit (Y i j)) (i j : GridIdx a) :
    Small 2 (√2 * gridX true x Y i j) := by
  have hU := small_U (a := a) (R := Y.toBlocks₁₁.toBlocks₁₁)
    (A := Y.toBlocks₁₁.toBlocks₁₂) (T := Y.toBlocks₁₁.toBlocks₂₂) hx
    (fun i j => hY (.inl (.inl i)) (.inl (.inl j)))
    (fun i j => hY (.inl (.inl i)) (.inl (.inr j)))
    (fun i j => hY (.inl (.inr i)) (.inl (.inr j)))
  rcases i with i | i <;> rcases j with j | j
  · change Small 2 (√2 * 0)
    rw [mul_zero]
    exact small_zero _
  · exact hU i j
  · exact hU j i
  · change Small 2 (√2 * 0)
    rw [mul_zero]
    exact small_zero _


private theorem grid_trace_digit {Y : Matrix (GridIdx a) (GridIdx a) ℝ}
    (hY : ∀ i j, Digit (Y i j)) :
    ∃ k : ℕ, Y.trace = k ∧ k ≤ 6 * a - 1 := by
  classical
  have h (i : GridIdx a) : Y i i = if Y i i = 1 then (1 : ℝ) else 0 := by
    rcases hY i i with h | h <;> simp [h]
  refine ⟨(univ.filter fun i => Y i i = 1).card, ?_, ?_⟩
  · rw [Matrix.trace]
    change (∑ i, Y i i) = _
    exact (sum_congr rfl fun i _ => h i).trans (sum_boole (fun i => Y i i = 1) univ)
  · refine (card_le_univ _).trans ?_
    simp only [GridIdx, LeftIdx, RightIdx, Fintype.card_sum, Fintype.card_fin]
    omega

private theorem small_offset {Y : Matrix (GridIdx a) (GridIdx a) ℝ} {c : ℝ}
    (hc : Digit c) (hY : ∀ i j, Digit (Y i j)) :
    Small (6 * a - 1) (gridN a * c - Y.trace) := by
  obtain ⟨k, hk, hbound⟩ := grid_trace_digit hY
  rw [hk, gridN]
  rcases hc with h | h
  · refine ⟨-(k : ℤ), by simp [h], ?_⟩
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hbound
  · refine ⟨((6 * a - 1 : ℕ) : ℤ) - k, by simp [h], ?_⟩
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ ((6 * a - 1 : ℕ) : ℤ) - k)]
    omega

private theorem small_pencil {c : ℝ} {x : IntCoord a → ℝ}
    (hc : Digit c) (hx : ∀ i, Digit (x i)) (hcx : c = 0 ∨ x = 0)
    (i j : IntIdx a) : Small (6 * a - 1 + 2) (pencilIntH c x i j) := by
  let H := gridH (x ∘ Sum.inr)
  let Y := c • (1 : Matrix (GridIdx a) (GridIdx a) ℝ) + H
  have hH (p q : GridIdx a) : Digit (H p q) := by
    rcases p with p | p <;> rcases q with q | q
    · exact hx (.inr (.inl s(p, q)))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hx (.inr (.inr s(p, q)))
  have hY (p q : GridIdx a) : Digit (Y p q) := by
    rcases hcx with h | h
    · simpa only [Y, h, zero_smul, zero_add] using hH p q
    · have hz : H = 0 := by
        ext r s
        unfold H
        rw [h]
        cases r <;> cases s <;> rfl
      simp only [Y, hz, add_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split
      · simpa only [mul_one] using hc
      · rw [mul_zero]
        exact Or.inl rfl
  have hX (p q : GridIdx a) : Small (6 * a - 1 + 2)
      (√2 * gridX true (x (.inl ())) Y p q) :=
    small_relax (small_X (hx _) hY p q) (by omega)
  rcases i with i | i <;> rcases j with j | j
  · change Small (6 * a - 1 + 2) (((gridN a * c - H.trace) •
      (1 : Matrix (GridIdx a) (GridIdx a) ℝ) + (2 : ℝ) • Y) i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    apply small_add _ (small_double (hY i j))
    split
    · rw [mul_one]
      exact small_offset hc hH
    · rw [mul_zero]
      exact small_zero _
  · exact hX i j
  · exact hX i j
  · exact small_relax (small_bit (hY i j)) (by omega)

/-- The constant coefficient of (14) has integer entries with magnitude at most N+2. -/
theorem pencilInt_integral (a : ℕ) (i j : IntIdx a) :
    ∃ z : ℤ, (z : ℝ) = pencilInt (a := a) 0 i j ∧ |z| ≤ ((6 * a - 1 : ℕ) : ℤ) + 2 := by
  simpa only [Small, pencilInt, Int.natCast_add, Nat.cast_ofNat] using
    small_pencil (c := 1) (x := 0) (Or.inr rfl) (fun _ => Or.inl rfl) (Or.inr rfl) i j

/-- Every variable coefficient of (14) satisfies the same integral bound. -/
theorem directionsInt_integral (a : ℕ) (v : IntCoord a) (i j : IntIdx a) :
    ∃ z : ℤ, (z : ℝ) = directionsInt a v i j ∧ |z| ≤ ((6 * a - 1 : ℕ) : ℤ) + 2 := by
  have hx (p : IntCoord a) : Digit ((Pi.single v 1 : IntCoord a → ℝ) p) := by
    rw [Pi.single_apply]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  simpa only [Small, directionsInt, Int.natCast_add, Nat.cast_ofNat] using
    small_pencil (c := 0) (x := Pi.single v 1) (Or.inl rfl) hx (Or.inl rfl) i j

end Fawzi.A

