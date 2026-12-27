import Fawzi.Common
import Fawzi.AGrid
import Mathlib.Data.Finset.Sym
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real

/-! # A: both explicit affine pencils

Symmetric matrices use *one* real coordinate per unordered pair, including
the diagonal.  The parameter c in the two homogeneous pencils is not a
coordinate of the body: the body is exactly the slice c = 1.
-/

noncomputable section
namespace Fawzi.A
open Matrix

abbrev LeftIdx (a : ℕ) := Fin a ⊕ Fin a
abbrev RightIdx (a : ℕ) := LeftIdx a ⊕ Fin (2 * a - 1)
abbrev GridIdx (a : ℕ) := LeftIdx a ⊕ RightIdx a
abbrev HCoord (a : ℕ) := Sym2 (LeftIdx a) ⊕ Sym2 (RightIdx a)
abbrev OrigCoord (a : ℕ) := Fin 3 ⊕ HCoord a
abbrev IntCoord (a : ℕ) := Unit ⊕ HCoord a
abbrev IntIdx (a : ℕ) := GridIdx a ⊕ GridIdx a
abbrev OrigIdx (a : ℕ) := IntIdx a ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))

variable {a : ℕ}

def gridH (y : HCoord a → ℝ) : Matrix (GridIdx a) (GridIdx a) ℝ :=
  fromBlocks (Matrix.of fun i j => y (.inl s(i, j))) 0 0
    (Matrix.of fun i j => y (.inr s(i, j)))

def gridX (integral : Bool) (x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) :
    Matrix (GridIdx a) (GridIdx a) ℝ :=
  let U := gridU integral x Y.toBlocks₁₁.toBlocks₁₁ Y.toBlocks₁₁.toBlocks₁₂
    Y.toBlocks₁₁.toBlocks₂₂
  fromBlocks 0 U Uᵀ 0

def gridN (a : ℕ) : ℝ := ↑(6 * a - 1 : ℕ)
def gridShift (a : ℕ) : ℝ := (32 / 33) * (1 / (4 * (gridN a + 2)))

def oneBlock (x : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => x

/-- The homogeneous LMI (2), with z read from the supplied matrix Y. -/
def gridLMI (l x u : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) (w : ℝ) :
    Matrix (OrigIdx a) (OrigIdx a) ℝ :=
  let Z := gridX false x Y
  let z := gridLast Y.toBlocks₁₁.toBlocks₁₂
  fromBlocks (fromBlocks (l • 1 + Y) Z Z Y) 0 0
    (fromBlocks (fromBlocks (oneBlock l) (oneBlock (z / 2)) (oneBlock (z / 2)) (oneBlock w))
      0 0 (fromBlocks (oneBlock (u - Y.trace / 2 - w)) 0 0 (oneBlock (l - u))))

/-- Homogenization of (3); coordinates 0,1,2 stand for X,v,ω. -/
def pencilOrigH (c : ℝ) (x : OrigCoord a → ℝ) : Matrix (OrigIdx a) (OrigIdx a) ℝ :=
  let V := x (.inl 1) + c * (31 / 33)
  let Y := gridH (x ∘ Sum.inr) + (c * gridShift a) • 1
  gridLMI ((c + V) / 2) (2 * x (.inl 0)) (8 * (c - V)) Y (x (.inl 2) + c * gridShift a)

/-- Homogenization of (14); the single scalar coordinate is ξ. -/
def pencilIntH (c : ℝ) (x : IntCoord a → ℝ) : Matrix (IntIdx a) (IntIdx a) ℝ :=
  let H := gridH (x ∘ Sum.inr)
  let Y := c • 1 + H
  let Z := (√2 : ℝ) • gridX true (x (.inl ())) Y
  fromBlocks ((gridN a * c - H.trace) • 1 + (2 : ℝ) • Y) Z Z Y

def pencilOrig (x : OrigCoord a → ℝ) := pencilOrigH 1 x
def pencilInt (x : IntCoord a → ℝ) := pencilIntH 1 x

def directionsOrig (a : ℕ) (i : OrigCoord a) := pencilOrigH 0 (Pi.single i 1)
def directionsInt (a : ℕ) (i : IntCoord a) := pencilIntH 0 (Pi.single i 1)

def setOrig (a : ℕ) : Set (OrigCoord a → ℝ) := {x | (pencilOrig x).PosSemidef}
def setInt (a : ℕ) : Set (IntCoord a → ℝ) := {x | (pencilInt x).PosSemidef}

end Fawzi.A
