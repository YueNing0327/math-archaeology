import Fawzi.ACompact
import Fawzi.APosDef
import Fawzi.Body

/-! Compactness and the interior condition on the full, unprojected spectrahedra. -/

namespace Fawzi.A
variable {a : ℕ}

theorem bodyOrig (ha : 0 < a) : Body (setOrig a) := by
  rw [setOrig_eq]
  refine ⟨isCompact_spectrahedron_of_no_ray _ ?_,
    zero_mem_interior_spectrahedron (pencilOrig_posDef a) (realizationOrig ha).2.2.1⟩
  intro x hx
  rw [← pencilOrigH_zero] at hx
  exact pencilOrigH_no_ray ha x hx

theorem bodyInt (ha : 0 < a) : Body (setInt a) := by
  rw [setInt_eq]
  refine ⟨isCompact_spectrahedron_of_no_ray _ ?_,
    zero_mem_interior_spectrahedron (pencilInt_posDef ha) (realizationInt a).2.2.1⟩
  intro x hx
  rw [← pencilIntH_zero] at hx
  exact pencilIntH_no_ray ha x hx

end Fawzi.A
