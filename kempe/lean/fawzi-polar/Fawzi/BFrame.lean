import Fawzi.BPencil

/-! The real frame at the base of the polar boundary patch.
The first h and last h coordinate axes, in increasing row order. -/

noncomputable section
namespace Fawzi.B

open Matrix
variable {m h : ℕ}

def outerIndex (hm : 2 * h < m) (k : Fin (2*h)) : Fin m :=
  ⟨if k.val < h then k.val else m - 2*h + k.val, by split <;> omega⟩

theorem outerIndex_injective (hm : 2 * h < m) : Function.Injective (outerIndex hm) := by
  intro i j hij
  have he := congrArg Fin.val hij
  simp only [outerIndex] at he
  split_ifs at he <;> omega

theorem outerIndex_outside (hm : 2 * h < m) (k : Fin (2*h)) :
    ¬ (h ≤ (outerIndex hm k).val ∧ (outerIndex hm k).val + h < m) := by
  simp only [outerIndex]
  split <;> omega

theorem exists_outerIndex (hm : 2 * h < m) (i : Fin m)
    (hi : ¬ (h ≤ i.val ∧ i.val + h < m)) : ∃ k, outerIndex hm k = i := by
  by_cases hi' : i.val < h
  · exact ⟨⟨i.val, by omega⟩, Fin.ext (ite_eq_left hi')⟩
  · refine ⟨⟨i.val - (m - 2*h), by omega⟩, Fin.ext ?_⟩
    simp only [outerIndex]
    split <;> omega

def outerFrame (hm : 2 * h < m) : Matrix (Fin m) (Fin (2*h)) ℝ :=
  Matrix.of fun i k => if i = outerIndex hm k then 1 else 0

theorem mul_outerFrame_apply {n : Type} (hm : 2 * h < m)
    (Z : Matrix n (Fin m) ℝ) (i : n) (k : Fin (2*h)) :
    (Z * outerFrame hm) i k = Z i (outerIndex hm k) := by
  simp [Matrix.mul_apply, outerFrame]

theorem outerFrame_orthonormal (hm : 2 * h < m) :
    (outerFrame hm)ᵀ * outerFrame hm = 1 := by
  ext i j
  rw [mul_outerFrame_apply, transpose_apply, Matrix.one_apply]
  simp [outerFrame, (outerIndex_injective hm).eq_iff, eq_comm]

theorem outerFrame_central_zero (hm : 2 * h < m) :
    centralMatrix ℝ m h * outerFrame hm = 0 := by
  ext i k
  rw [mul_outerFrame_apply]
  by_cases he : i = outerIndex hm k
  · subst i
    simp [centralMatrix, outerIndex_outside hm k]
  · simp [centralMatrix, he]

theorem outerFrame_zero_iff (hm : 2 * h < m) (Z : Matrix (Fin m) (Fin m) ℝ)
    (hZ : Z.IsSymm) :
    (∀ i j : Fin m, i ≤ j → ¬ (h ≤ i.val ∧ j.val + h < m) → Z i j = 0) ↔
      Z * outerFrame hm = 0 := by
  constructor
  · intro he
    ext i k
    rw [mul_outerFrame_apply]
    have ho := outerIndex_outside hm k
    rcases le_total i (outerIndex hm k) with hij | hij
    · exact he _ _ hij (by omega)
    · rw [hZ.apply (outerIndex hm k) i]
      exact he _ _ hij (by omega)
  · intro he i j hij hnot
    have hz (a b : Fin m) (hb : ¬ (h ≤ b.val ∧ b.val + h < m)) : Z a b = 0 := by
      obtain ⟨k, rfl⟩ := exists_outerIndex hm b hb
      rw [← mul_outerFrame_apply hm Z a k, he]
      rfl
    by_cases hi : h ≤ i.val
    · exact hz i j (by omega)
    · rw [hZ.apply j i]
      exact hz j i (by omega)

theorem outerFrame_gram (hm : 2 * h < m) :
    outerFrame hm * (outerFrame hm)ᵀ = 1 - centralMatrix ℝ m h := by
  ext i j
  by_cases hi : h ≤ i.val ∧ i.val + h < m
  · have hne (k : Fin (2*h)) : i ≠ outerIndex hm k := by
      rintro rfl
      exact outerIndex_outside hm k hi
    simp [Matrix.mul_apply, outerFrame, hne, Matrix.one_apply, centralMatrix, hi]
  · obtain ⟨k, rfl⟩ := exists_outerIndex hm i hi
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [outerFrame, Matrix.one_apply, centralMatrix, hi, eq_comm]
    · intro l _ hne
      have hneq : outerIndex hm k ≠ outerIndex hm l :=
        (outerIndex_injective hm).ne hne.symm
      simp [outerFrame, hneq]
    · simp

theorem outerFrame_posDef (hm : 2 * h < m) (c : ℝ) (hc : 0 < c) :
    (c • centralMatrix ℝ m h + outerFrame hm * (outerFrame hm)ᵀ).PosDef := by
  rw [outerFrame_gram]
  have hd : c • centralMatrix ℝ m h + (1 - centralMatrix ℝ m h) =
      diagonal (fun i : Fin m => if h ≤ i.val ∧ i.val + h < m then c else 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : h ≤ i.val ∧ i.val + h < m <;> simp [centralMatrix, hi]
    · simp [centralMatrix, hij]
  rw [hd, posDef_diagonal_iff]
  intro i
  split
  · exact hc
  · exact zero_lt_one

end Fawzi.B
