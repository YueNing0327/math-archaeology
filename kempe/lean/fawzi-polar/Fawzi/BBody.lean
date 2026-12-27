import Fawzi.Body
import Fawzi.BPencilBasis

/-! The displayed integer pencil defines a real body in all the specified orders. -/

noncomputable section
namespace Fawzi.B

def pencilSet (m h : ℕ) : Set (PencilIndex m h → ℝ) :=
  spectrahedron (constantMatrix ℝ m) (@directionMatrix ℝ _ m h)

theorem pencil_realization (m h : ℕ) :
    Realization m (pencilSet m h) (constantMatrix ℝ m) (@directionMatrix ℝ _ m h) :=
  ⟨Fintype.card_fin m, constantMatrix_isSymm ℝ m, directionMatrix_isSymm ℝ, rfl⟩

theorem pencil_body {m h : ℕ} (h0 : 0 < h) (hm : 2 * h < m) :
    Body (pencilSet m h) :=
  body_of_trace_zero (constantMatrix_posDef m) (directionMatrix_isSymm ℝ)
    (trace_directionMatrix ℝ (by omega)) (directionMatrix_linearIndependent ℝ h0 hm)

theorem explicit_pencil_body {m : ℕ} (hm : 15 ≤ m) :
    Realization m (pencilSet m (m / 4)) (constantMatrix ℝ m)
      (@directionMatrix ℝ _ m (m / 4)) ∧ Body (pencilSet m (m / 4)) :=
  ⟨pencil_realization _ _, pencil_body (by omega) (by omega)⟩

end Fawzi.B
