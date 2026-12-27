import Fawzi.BPencil

/-! # B. The concrete projection and trace pairings
Trace is bilinear (not sesquilinear), including over the complex numbers. -/

namespace Fawzi.B

open Matrix Finset

variable {m h : ℕ}

def coefficientMatrix (K : Type*) [Field K] {m h : ℕ} :
    Option (PencilIndex m h) → Matrix (Fin m) (Fin m) K
  | none => constantMatrix K m
  | some i => directionMatrix K i

def projection (K : Type*) [Field K] (m h : ℕ) :
    Matrix (Fin m) (Fin m) K →ₗ[K] (Option (PencilIndex m h) → K) where
  toFun Z i := (coefficientMatrix K i * Z).trace
  map_add' X Y := by ext; simp [Matrix.mul_add]
  map_smul' c X := by ext; simp

variable {K : Type*} [Field K] {Z : Matrix (Fin m) (Fin m) K}

theorem projection_apply (i : Option (PencilIndex m h)) :
    projection K m h Z i = (coefficientMatrix K i * Z).trace := rfl

theorem projection_none :
    projection K m h Z none = (constantMatrix K m * Z).trace := rfl

theorem projection_some (i : PencilIndex m h) :
    projection K m h Z (some i) = (directionMatrix K i * Z).trace := rfl

theorem trace_lineMatrix_mul (hs : Z.IsSymm) (s a : ℕ) :
    (lineMatrix K m s a * Z).trace = moment Z s a := by
  let f : Fin m × Fin m → K := fun p => lineMatrix K m s a p.1 p.2 * Z p.2 p.1
  let u : Fin m × Fin m → K := fun p => if p.1 ≤ p.2 then f p else 0
  let v : Fin m × Fin m → K := fun p => if p.1 < p.2 then f p else 0
  have hf : ∀ p, f p = u p + v (Prod.swap p) := by
    rintro ⟨i,j⟩
    have hsym : f (j,i) = f (i,j) := by
      simp only [f, (lineMatrix_isSymm K m s a).apply i j, hs.apply i j]
    rcases le_or_gt i j with hij | hij
    · simp [u, v, hij, not_lt.mpr hij]
    · simp [u, v, hij, not_le.mpr hij, hsym]
  have hmain : (lineMatrix K m s a * Z).trace = ∑ p, f p := by
    rw [Fintype.sum_prod_type]; rfl
  rw [hmain, Finset.sum_congr rfl (fun p _ => hf p), Finset.sum_add_distrib]
  have hswap : (∑ p, v (Prod.swap p)) = ∑ p, v p :=
    (Equiv.prodComm (Fin m) (Fin m)).sum_comp v
  rw [hswap, ← Finset.sum_add_distrib, moment, upperLine, Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rcases lt_trichotomy i j with hij | hij | hij
  · have hmin := min_eq_left (Fin.le_def.mp hij.le)
    by_cases he : i.val + j.val = s
    · simp only [u, v, f, weight, lineMatrix, of_apply, he, hmin, hij.ne, hij.le,
        hij, hs.apply i j, ite_true, ite_false, and_self, two_mul, add_mul]
    · simp [u, v, f, lineMatrix, he]
  · subst j
    by_cases he : i.val + i.val = s <;> simp [u, v, f, weight, lineMatrix, he]
  · simp [u, v, not_le.mpr hij, not_lt.mpr hij.le]

end Fawzi.B
