import Fawzi.BGenericRank
import Fawzi.BNormalRank
import Fawzi.BPencilEquation

/-! # B: unconditional generic injectivity and normal rank for the explicit pencil -/
noncomputable section
namespace Fawzi.B
open Matrix MvPolynomial

variable {m h : ℕ}

/-- The normal has rank at most m-2h on the entire cone image, and exactly
m-2h away from the vanishing set of a homogeneous polynomial which is not
identically zero on the image. -/
def HasGenericNormalRank (F : MvPolynomial (Option (PencilIndex m h)) ℂ) : Prop :=
  let N := normal (coefficientMatrix ℂ) F
  (∀ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm → Y.rank ≤ 2*h →
    (N.map (eval (projection ℂ m h Y))).rank + 2*h ≤ m) ∧
  ∃ D : MvPolynomial (Option (PencilIndex m h)) ℂ,
    D.IsHomogeneous ((m-2*h) * (F.totalDegree-1)) ∧
    aeval (pencilCoordinates ℂ m h) D ≠ 0 ∧
    ∀ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection ℂ m h Y) D ≠ 0 →
      (N.map (eval (projection ℂ m h Y))).rank = m - 2*h

theorem pencil_birational_and_normal_rank (h0 : 0 < h) (hm : 2*h < m) :
    HasPencilInverse ℂ m h ∧
      ∃ F : MvPolynomial (Option (PencilIndex m h)) ℂ,
        Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
        (∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) ∧
        HasGenericNormalRank F := by
  obtain ⟨F, hF, hh, hgen, i, hpart⟩ := pencil_equation ℂ h0 hm
  have hf := (pencilCoordinates_eq_zero F).mp ((hgen F).mpr (dvd_refl _))
  rw [ne_eq, pencilCoordinates_eq_zero] at hpart
  push Not at hpart
  obtain ⟨Y₀, hs, hr, hrank⟩ := exists_normal_rank h0 hm F hf ⟨i, hpart⟩
  have hann := normal_mul (coefficientMatrix_isSymm ℂ) (projection ℂ m h)
    (fun _ _ => rfl) F hf
  exact ⟨pencil_inverse_of_normal h0 hm F hh hf Y₀ hs hr hrank,
    F, hF, hh, hgen, pencil_normal_rank_le _ hm hann,
    pencil_normal_rank_generic _ hm (normal_homogeneous _ hh) hann Y₀ hs hr hrank⟩

theorem pencil_birational (h0 : 0 < h) (hm : 2*h < m) : HasPencilInverse ℂ m h :=
  (pencil_birational_and_normal_rank h0 hm).1

end Fawzi.B

