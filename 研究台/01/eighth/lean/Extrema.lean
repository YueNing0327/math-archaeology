/-
SPDX-License-Identifier: Apache-2.0
Two exact extrema under identical labelled one-coordinate deletions.
-/
import Witness
import Parity

noncomputable section
namespace ProjectionEighth

/-- Absolute difference of the two optimal one-guess success rates.
The extra observable may be the histogram, the energy, or something else. -/
def Gaps (ι : Type*) [Fintype ι] [DecidableEq ι] {α : Type*}
    (observable : Table (ι → Bool) → α) : Set ℝ :=
  {r | ∃ A B : Table (ι → Bool), (∀ x z, 0 ≤ A x z) ∧ (∀ x z, 0 ≤ B x z) ∧
    SameFaces A B ∧ observable A = observable B ∧ 0 < total A ∧
    |hits A - hits B| = r * total A}

/-- With the full cell histogram the largest gap is exactly 1/8,
starting with two visible bits and one response bit. -/
theorem histogram_extremum (k : ℕ) :
    IsGreatest (Gaps (Fin (2+k)) cells) (1/8) := by
  constructor
  · obtain ⟨A,B,ha,hb,hf,hc,hm,_,_,he⟩ := sharp_all k
    exact ⟨A,B,ha,hb,hf,hc,hm.symm ▸ (by positivity : (0:ℝ) < 16*2^k),by linarith only [he]⟩
  · rintro r ⟨A,B,ha,hb,hf,hc,hm,he⟩
    apply le_of_mul_le_mul_right _ hm
    linarith only [he,cube_bound ha hb hf hc]

/-- With just the sum of squared cell masses the largest gap is
(m-2)/(3m-2), where m is the number of input words. -/
theorem moment_extremum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card (ι → Bool)) :
    IsGreatest (Gaps ι energy)
      (((Fintype.card (ι → Bool) : ℝ)-2) / (3*(Fintype.card (ι → Bool) : ℝ)-2)) := by
  have m : 2 ≤ (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast hm
  have p : 0 < 3*(Fintype.card (ι → Bool) : ℝ)-2 := by linarith
  constructor
  · obtain ⟨A,B,ha,hb,hf,hc,ht,_,_,he⟩ := cube_moment_sharp hm
    refine ⟨A,B,ha,hb,hf,hc,ht.symm ▸ p,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff p.ne',mul_comm]
    exact he
  · rintro r ⟨A,B,ha,hb,hf,hc,ht,he⟩
    apply le_of_mul_le_mul_right _ ht
    rw [div_mul_eq_mul_div,le_div_iff₀ p,← he,mul_comm]
    exact cube_moment_bound ha hb hf hc m

end ProjectionEighth
