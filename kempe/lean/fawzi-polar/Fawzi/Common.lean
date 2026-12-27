import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Instances.Real.Lemmas

/-! Coordinates are arbitrary finite types. The cardinality of κ is the actual LMI size,
not the number of parameters. No projection occurs in the definition of the body. -/

noncomputable section
namespace Fawzi

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def polar (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∀ x ∈ S, dotProduct y x ≤ 1}

def support (S : Set (ι → ℝ)) (y : ι → ℝ) : ℝ :=
  sSup ((fun x => dotProduct y x) '' S)

def BoundaryEquation (S : Set (ι → ℝ)) (P : MvPolynomial ι ℝ) : Prop :=
  P ≠ 0 ∧ ∀ y ∈ frontier (polar S), MvPolynomial.eval y P = 0

def HasEquation (S : Set (ι → ℝ)) : Prop :=
  ∃ P, BoundaryEquation S P

def DegreeBound (S : Set (ι → ℝ)) (test : ℕ → Prop) : Prop :=
  ∀ P, BoundaryEquation S P → test P.totalDegree

def Body (S : Set (ι → ℝ)) : Prop := IsCompact S ∧ 0 ∈ interior S

def affineMatrix (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) (x : ι → ℝ) :
    Matrix κ κ ℝ := M + ∑ i, x i • L i

def spectrahedron (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) : Set (ι → ℝ) :=
  {x | (affineMatrix M L x).PosSemidef}

def Realization (m : ℕ) (S : Set (ι → ℝ)) (M : Matrix κ κ ℝ)
    (L : ι → Matrix κ κ ℝ) : Prop :=
  Fintype.card κ = m ∧ M.IsSymm ∧ (∀ i, (L i).IsSymm) ∧ S = spectrahedron M L

def Verified (m : ℕ) (S : Set (ι → ℝ)) (M : Matrix κ κ ℝ)
    (L : ι → Matrix κ κ ℝ) (test : ℕ → Prop) : Prop :=
  Realization m S M L ∧ Body S ∧ HasEquation S ∧ DegreeBound S test

def A.target (a d : ℕ) : Prop := 2 ^ (a ^ 2) ≤ d

def B.target (m d : ℕ) : Prop := 2 ^ (m ^ 2) ≤ d ^ 8

end Fawzi
