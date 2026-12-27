import Fawzi.BMoment
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # B. The integer antidiagonal pencil
Zero based. Index none represents the central projector.
All matrices are defined over commutative rings, including the integers. -/

namespace Fawzi.B
open Matrix Finset

abbrev LineIndex (m h : ℕ) :=
  {p : Fin (2*m) × Fin h // p.2.val < (upperLine m p.1.val).card ∧ 0 < p.1.val}
abbrev PencilIndex (m h : ℕ) := Option (LineIndex m h)

section Construction
variable (K : Type*) [CommRing K]

def lineMatrix (m s a : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j =>
    if i.val + j.val = s then (((min i.val j.val + 1 : ℕ) : K) ^ a) else 0

def centralMatrix (m h : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if i = j ∧ h ≤ i.val ∧ i.val + h < m then 1 else 0

def constantMatrix (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => ∑ u : Fin m, ((u.val + 1 : ℕ) : K) ^ (i.val + j.val)

variable {m h : ℕ}

def rawMatrix : PencilIndex m h → Matrix (Fin m) (Fin m) K
  | none => centralMatrix K m h
  | some p => lineMatrix K m p.val.1.val p.val.2.val

def directionMatrix (i : PencilIndex m h) : Matrix (Fin m) (Fin m) K :=
  rawMatrix K i - (rawMatrix K i).trace • lineMatrix K m 0 0

theorem lineMatrix_isSymm (m s a : ℕ) : (lineMatrix K m s a).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [lineMatrix, of_apply, Nat.add_comm j.val i.val, min_comm j.val i.val]

theorem centralMatrix_isSymm (m h : ℕ) : (centralMatrix K m h).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases hij : i = j
  · subst j; rfl
  · simp [centralMatrix, hij, Ne.symm hij]

theorem constantMatrix_isSymm (m : ℕ) : (constantMatrix K m).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [constantMatrix, of_apply, Nat.add_comm j.val i.val]

theorem rawMatrix_isSymm (i : PencilIndex m h) : (rawMatrix K i).IsSymm := by
  cases i with
  | none => exact centralMatrix_isSymm K _ _
  | some _ => exact lineMatrix_isSymm K _ _ _

theorem directionMatrix_isSymm (i : PencilIndex m h) : (directionMatrix K i).IsSymm :=
  (rawMatrix_isSymm K i).sub ((lineMatrix_isSymm K m 0 0).smul _)

theorem trace_firstLine (hm : 0 < m) : (lineMatrix K m 0 0).trace = 1 := by
  unfold Matrix.trace
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [lineMatrix]
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp [lineMatrix, hi']
  · simp

theorem trace_directionMatrix (hm : 0 < m) (i : PencilIndex m h) :
    (directionMatrix K i).trace = 0 := by
  rw [directionMatrix, trace_sub, trace_smul, trace_firstLine K hm, smul_eq_mul, mul_one, sub_self]

theorem constantMatrix_integer (m : ℕ) (i j : Fin m) :
    ((constantMatrix ℤ m i j : ℤ) : K) = constantMatrix K m i j := by
  simp [constantMatrix]

theorem rawMatrix_integer (p : PencilIndex m h) (i j : Fin m) :
    ((rawMatrix ℤ p i j : ℤ) : K) = rawMatrix K p i j := by
  cases p <;> simp only [rawMatrix, centralMatrix, lineMatrix, of_apply, apply_ite Int.cast,
    Int.cast_pow, Int.cast_natCast, Int.cast_zero, Int.cast_one]

theorem directionMatrix_integer (p : PencilIndex m h) (i j : Fin m) :
    ((directionMatrix ℤ p i j : ℤ) : K) = directionMatrix K p i j := by
  have ht : (((rawMatrix ℤ p).trace : ℤ) : K) = (rawMatrix K p).trace := by
    simp [Matrix.trace, rawMatrix_integer]
  simp only [directionMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    ht, rawMatrix_integer]
  simp [lineMatrix, apply_ite Int.cast]

theorem constantMatrix_eq_vandermonde (m : ℕ) :
    constantMatrix K m =
      (vandermonde (fun u : Fin m => ((u.val + 1 : ℕ) : K)))ᵀ *
       vandermonde (fun u : Fin m => ((u.val + 1 : ℕ) : K)) := by
  ext i j
  simp only [constantMatrix, of_apply, Matrix.mul_apply, Matrix.transpose_apply, vandermonde_apply, pow_add]

end Construction

theorem constantMatrix_posDef (m : ℕ) : (constantMatrix ℝ m).PosDef := by
  rw [constantMatrix_eq_vandermonde, ← conjTranspose_eq_transpose_of_trivial]
  apply Matrix.PosDef.conjTranspose_mul_self
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_vandermonde_ne_zero_iff]
  intro i j hij
  have h : i.val + 1 = j.val + 1 := Nat.cast_injective (R := ℝ) hij
  omega

end Fawzi.B
