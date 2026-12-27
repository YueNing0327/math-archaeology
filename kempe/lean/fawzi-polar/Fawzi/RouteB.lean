import Fawzi.BRankDegree
import Fawzi.BBranchPatch
import Fawzi.BPencilBranch
import Fawzi.BRealEquation

/-! The exact number belongs to a single real-defined complex irreducible
branch. It is only a lower bound for the equation of the full boundary. -/

open MvPolynomial

namespace Fawzi.B

variable {m h : ℕ}

/-- The branch is defined over ℝ and contains a Zariski dense subset of
the real polar frontier, obtained from a genuine open set of Gram parameters. -/
theorem exact_branch (h0 : 0 < h) (hm : 2*h < m) :
    ∃ f : MvPolynomial (PencilIndex m h) ℂ,
      IsBoundaryBranch (pencilSet m h) f ∧
      (∃ p : MvPolynomial (PencilIndex m h) ℝ, MvPolynomial.map Complex.ofRealHom p = f) ∧
      (f.totalDegree : ℝ) = degreeProduct (2*h) (m-2*h) ∧
      DegreeBound (pencilSet m h) (fun d => f.totalDegree ≤ d) ∧
      ∃ V : Set (Matrix (Fin m) (Fin (2*h)) ℝ), IsOpen V ∧ outerFrame hm ∈ V ∧
        realPatchPoint '' V ⊆ realPolarFrontier (pencilSet m h) ∧
        vanishingIdeal ℂ (realPatchPoint '' V) = Ideal.span {f} := by
  obtain ⟨F, hi, hf, hgen, _, P, hp⟩ := pencil_real_equation h0 hm
  obtain ⟨hc, hd, hb⟩ := pencil_branch_of_generator h0 hm hi hf hgen
  obtain ⟨V, ho, hmV, hv, he, _⟩ := pencil_real_patch_dense h0 hm hf hgen
  refine ⟨signedChart F, hc, ?_, ?_, hd.symm ▸ hb, V, ho, hmV, hv, he⟩
  · rw [← hp]
    exact signedChart_real P
  · rw [hd]
    exact pencil_degree_product h0 hm hi.ne_zero hf hgen

theorem degree_of_pencil (hm : 15 ≤ m) :
    DegreeBound (pencilSet m (m / 4)) (target m) := by
  obtain ⟨f, _, _, hd, hb, _⟩ := exact_branch (m := m) (h := m/4) (by omega) (by omega)
  intro P hP
  apply nat_bound_of_degreeProduct_le hm
  rw [← hd]
  exact_mod_cast hb P hP

theorem verified (hm : 15 ≤ m) :
    Verified m (pencilSet m (m / 4)) (constantMatrix ℝ m)
      (@directionMatrix ℝ _ m (m / 4)) (target m) := by
  obtain ⟨hr, hb⟩ := explicit_pencil_body hm
  exact ⟨hr, hb, hasEquation_of_posDef (constantMatrix_posDef m)
    (directionMatrix_isSymm ℝ) hb, degree_of_pencil hm⟩

end Fawzi.B
