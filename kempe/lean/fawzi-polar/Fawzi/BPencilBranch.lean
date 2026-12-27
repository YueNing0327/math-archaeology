import Fawzi.BBranch
import Fawzi.BBoundaryRelation
import Fawzi.KKTEquation

/-! B: an actual affine branch from the projected cone equation. -/

open MvPolynomial
namespace Fawzi.B

theorem pencil_branch_of_generator {m h : ℕ} (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hi : Irreducible F) (hf : F.IsHomogeneous F.totalDegree)
    (hgen : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) :
    IsBoundaryBranch (pencilSet m h) (signedChart F) ∧
      (signedChart F).totalDegree = F.totalDegree ∧
      DegreeBound (pencilSet m h) (fun d => F.totalDegree ≤ d) := by
  have he : HasEquation (pencilSet m h) :=
    hasEquation_of_posDef (constantMatrix_posDef m) (directionMatrix_isSymm ℝ) (pencil_body h0 hm)
  exact boundary_branch hi hf he fun _ hp => (hgen _).mp (signedHomogenize_relation h0 hm hp)

end Fawzi.B
