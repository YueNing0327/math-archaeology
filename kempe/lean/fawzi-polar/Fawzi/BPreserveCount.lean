import Fawzi.BPreserve
import Fawzi.BNormalRank
import Fawzi.BPencilEquation
import Fawzi.BHilbertStandard
import Fawzi.BPathBound
import Fawzi.BDimension
import Fawzi.BPencilRecovery

/-! # B: from the image equation to counting top-dimensional supports -/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {m h : ℕ}

theorem pencil_degree_card_of_normal
    (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) K}
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q)
    (Y₀ : Matrix (Fin m) (Fin m) K) (hs : Y₀.IsSymm) (hr : Y₀.rank ≤ 2*h)
    (hrank : m ≤ 2*h + ((normal (coefficientMatrix K) F).map
      (eval (projection K m h Y₀))).rank) :
    F.totalDegree = Nat.card {s : Finset (Cell m) // Standard (2*h) s ∧
      s.card = m*(m+1)/2 - (m-2*h)*(m-2*h+1)/2} := by
  let n := m*(m+1)/2 - (m-2*h)*(m-2*h+1)/2
  have hcard : Fintype.card (PencilIndex m h) = n :=
    pencilIndex_card (r := m-2*h) (by omega) h0
  have hn : 0 < n := hcard ▸ Fintype.card_pos
  have hbound : ∀ s : Finset (Cell m), Standard (2*h) s → s.card ≤ n :=
    fun _ hstd => hstd.card_le
  have hf := (pencilCoordinates_eq_zero F).mp ((hker F).mpr (dvd_refl _))
  have he := pencil_degree_preserved h0 hm hcard hn hF hh hker
    (standardHilbert_natDegree hbound) (fun _ hk => standardHilbert_eval_cone K m (2*h) hk)
    (normal (coefficientMatrix K) F) (normal_homogeneous _ hh)
    (normal_mul (coefficientMatrix_isSymm K) (projection K m h) (fun _ _ => rfl) F hf)
    Y₀ hs hr hrank
  rw [standardHilbert_coeff hn hbound] at he
  exact Nat.cast_injective (R := ℝ)
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n-1)))).mp he.symm)

/-- No regularity assumption remains: a nonzero derivative on the cone exists by
minimal degree, and the real open patch supplies a full-rank normal. -/
theorem pencil_degree_card
    (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) :
    F.totalDegree = Nat.card {s : Finset (Cell m) // Standard (2*h) s ∧
      s.card = m*(m+1)/2 - (m-2*h)*(m-2*h+1)/2} := by
  have := coneRing_domain ℂ m (2*h)
  have hf := (pencilCoordinates_eq_zero F).mp ((hker F).mpr (dvd_refl _))
  obtain ⟨i, hi⟩ := nonzero_generic_partial _ hF hh hker
  rw [Ne, pencilCoordinates_eq_zero] at hi
  push Not at hi
  obtain ⟨Y₀,hs,hr,hrank⟩ := exists_normal_rank h0 hm F hf ⟨i,hi⟩
  exact pencil_degree_card_of_normal h0 hm hF hh hker Y₀ hs hr hrank

theorem pencil_equation_with_degree_card (h0 : 0 < h) (hm : 2*h < m) :
    ∃ F : MvPolynomial (Option (PencilIndex m h)) ℂ,
      Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) ∧
      F.totalDegree = Nat.card {s : Finset (Cell m) // Standard (2*h) s ∧
        s.card = m*(m+1)/2 - (m-2*h)*(m-2*h+1)/2} := by
  obtain ⟨F,hF,hh,hker,_⟩ := pencil_equation ℂ h0 hm
  exact ⟨F,hF,hh,hker,pencil_degree_card h0 hm hF.ne_zero hh hker⟩

end Fawzi.B
