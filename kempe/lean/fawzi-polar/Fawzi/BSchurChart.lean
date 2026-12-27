import Fawzi.BFrame
import Fawzi.BDimension
import Fawzi.BConePrime
import Fawzi.BConeProjection

/-! # B: coordinates of the principal Schur chart

We keep the outer indices in their original order. The free coordinates are
the upper entries with at least one exterior index. They give the symmetric
principal block and the off-diagonal rectangle, without any repetitions.
-/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {m h : ℕ}

abbrev SchurIndex (m h : ℕ) :=
  {p : Fin m × Fin m // p.1 ≤ p.2 ∧ ¬(h ≤ p.1.val ∧ p.2.val + h < m)}

def schurIndex (hm : 2*h < m) (i : Fin m) (k : Fin (2*h)) : SchurIndex m h :=
  ⟨(min i (outerIndex hm k), max i (outerIndex hm k)), min_le_max, by
    have h₁ := outerIndex_outside hm k
    have h₂ := min_le_right i (outerIndex hm k)
    have h₃ := le_max_right i (outerIndex hm k)
    dsimp
    omega⟩

section Data

variable {R : Type*}

def schurColumns (hm : 2*h < m) (x : SchurIndex m h → R) : Matrix (Fin m) (Fin (2*h)) R :=
  Matrix.of fun i k => x (schurIndex hm i k)

def schurBlock (hm : 2*h < m) (x : SchurIndex m h → R) : Matrix (Fin (2*h)) (Fin (2*h)) R :=
  (schurColumns hm x).submatrix (outerIndex hm) id

theorem schurBlock_isSymm (hm : 2*h < m) (x : SchurIndex m h → R) :
    (schurBlock hm x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change x (schurIndex hm (outerIndex hm j) i) = x (schurIndex hm (outerIndex hm i) j)
  exact congrArg x (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))

theorem schurColumns_read (hm : 2*h < m) (Y : Matrix (Fin m) (Fin m) R) (hs : Y.IsSymm) :
    schurColumns hm (fun p => Y p.val.1 p.val.2) = Y.submatrix id (outerIndex hm) := by
  ext i k
  rcases le_total i (outerIndex hm k) with hle|hle
  · simp [schurColumns, schurIndex, min_eq_left hle, max_eq_right hle]
  · simp [schurColumns, schurIndex, min_eq_right hle, max_eq_left hle, hs.apply i]

theorem schurBlock_read (hm : 2*h < m) (Y : Matrix (Fin m) (Fin m) R) (hs : Y.IsSymm) :
    schurBlock hm (fun p => Y p.val.1 p.val.2) = Y.submatrix (outerIndex hm) (outerIndex hm) := by
  rw [schurBlock, schurColumns_read hm Y hs]
  rfl

theorem read_of_schurColumns (hm : 2*h < m) (x : SchurIndex m h → R)
    (Y : Matrix (Fin m) (Fin m) R) (hs : Y.IsSymm)
    (hc : Y.submatrix id (outerIndex hm) = schurColumns hm x) :
    (fun p : SchurIndex m h => Y p.val.1 p.val.2) = x := by
  funext p
  have he (i : Fin m) (k : Fin (2*h)) : Y i (outerIndex hm k) = x (schurIndex hm i k) :=
    congrFun (congrFun hc i) k
  obtain ⟨⟨i,j⟩, hij, hext⟩ := p
  change i ≤ j at hij
  change ¬ (h ≤ i.val ∧ j.val + h < m) at hext
  by_cases hi : h ≤ i.val
  · obtain ⟨k,rfl⟩ := exists_outerIndex hm j (by omega)
    refine (he i k).trans (congrArg x (Subtype.ext ?_))
    exact Prod.ext (min_eq_left hij) (max_eq_right hij)
  · obtain ⟨k,rfl⟩ := exists_outerIndex hm i (by omega)
    refine (hs.apply _ _).trans ((he j k).trans (congrArg x (Subtype.ext ?_)))
    exact Prod.ext (min_eq_right hij) (max_eq_left hij)

end Data

variable {K : Type*} [Field K]

/-- The ordinary Schur completion on det P ≠ 0. In reordered coordinates
it has lower right block Qᵀ P⁻¹ Q. -/
theorem schur_completion (hm : 2*h < m) (x : SchurIndex m h → K)
    (hd : (schurBlock hm x).det ≠ 0) :
    ∃ y ∈ symmetricRankCone K (Fin m) (2*h), y ∘ (Subtype.val : SchurIndex m h → _) = x := by
  let L := schurColumns hm x
  let P := schurBlock hm x
  let Y := L * P⁻¹ * Lᵀ
  have hs : Y.IsSymm := by
    unfold Y Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, (schurBlock_isSymm hm x).inv.eq,
      Matrix.mul_assoc]
  have hc : Y.submatrix id (outerIndex hm) = L := by
    rw [show Y = L * P⁻¹ * Lᵀ from rfl, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id, ← transpose_submatrix]
    change L * P⁻¹ * Pᵀ = L
    rw [(schurBlock_isSymm hm x).eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]
  have hr : Y.rank ≤ 2*h :=
    (rank_mul_le_left _ _).trans ((L * P⁻¹).rank_le_card_width.trans_eq (Fintype.card_fin _))
  exact ⟨fun ij => Y ij.1 ij.2, ⟨hs, hr⟩, read_of_schurColumns hm x Y hs hc⟩

/-- A denominator-cleared Schur identity. The right hand side is
polynomial in the retained coordinates. It holds even for singular
principal blocks; the proof uses the Gram factorization, not density. -/
theorem schur_adjugate_identity [IsAlgClosed K] [CharZero K] (hm : 2*h < m)
    (y : Fin m × Fin m → K) (hy : y ∈ symmetricRankCone K (Fin m) (2*h)) :
    let x := y ∘ (Subtype.val : SchurIndex m h → _)
    (schurBlock hm x).det • asMatrix y =
      schurColumns hm x * (schurBlock hm x).adjugate * (schurColumns hm x)ᵀ := by
  let x := y ∘ (Subtype.val : SchurIndex m h → _)
  have hP : schurBlock hm x = (asMatrix y).submatrix (outerIndex hm) (outerIndex hm) :=
    schurBlock_read hm (asMatrix y) hy.1
  have hL : schurColumns hm x = (asMatrix y).submatrix id (outerIndex hm) :=
    schurColumns_read hm (asMatrix y) hy.1
  dsimp only
  rw [hP, hL]
  obtain ⟨U,hU⟩ := symmetric_gram hy.1 hy.2
  let W := U.submatrix (outerIndex hm) id
  have h₁ : (asMatrix y).submatrix (outerIndex hm) (outerIndex hm) = W * Wᵀ := by
    rw [← hU, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  have h₂ : (asMatrix y).submatrix id (outerIndex hm) = U * Wᵀ := by
    rw [← hU, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
    rfl
  rw [h₁, h₂, ← hU, adjugate_mul_distrib, det_mul, transpose_mul, transpose_transpose]
  rw [Matrix.mul_assoc U Wᵀ, ← Matrix.mul_assoc Wᵀ, mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc U _ (W * Uᵀ),
      ← Matrix.mul_assoc W.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, smul_smul, mul_comm]

def schurDenominator (K : Type*) [Field K] (hm : 2*h < m) :
    MvPolynomial (SchurIndex m h) K :=
  (schurBlock hm X).det

def schurNumerator (K : Type*) [Field K] (hm : 2*h < m) :
    Matrix (Fin m) (Fin m) (MvPolynomial (SchurIndex m h) K) :=
  schurColumns hm X * (schurBlock hm X).adjugate * (schurColumns hm X)ᵀ

theorem schurDenominator_eval (hm : 2*h < m) (x : SchurIndex m h → K) :
    aeval x (schurDenominator K hm) = (schurBlock hm x).det := by
  change eval x (schurBlock hm X).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext
  simp [schurBlock, schurColumns]

theorem schurDenominator_ne_zero (K : Type*) [Field K] (hm : 2*h < m) :
    schurDenominator K hm ≠ 0 := by
  let p : Matrix (Fin m) (Fin m) K := 1
  let x : SchurIndex m h → K := fun ij => p ij.val.1 ij.val.2
  have hP : schurBlock hm x = 1 := by
    rw [show schurBlock hm x = p.submatrix (outerIndex hm) (outerIndex hm)
      from schurBlock_read hm p Matrix.isSymm_one]
    ext i j
    simp [p, Matrix.one_apply, (outerIndex_injective hm).eq_iff]
  intro he
  have hd := schurDenominator_eval hm x
  rw [he, map_zero, hP, Matrix.det_one] at hd
  exact zero_ne_one hd

theorem schurNumerator_eval (hm : 2*h < m) (x : SchurIndex m h → K) :
    (schurNumerator K hm).map (eval x) =
      schurColumns hm x * (schurBlock hm x).adjugate * (schurColumns hm x)ᵀ := by
  have hl : (schurColumns hm X).map (eval x) = schurColumns hm x := by
    ext; simp [schurColumns]
  have hp : (schurBlock hm X).map (eval x) = schurBlock hm x := by
    ext; simp [schurBlock, schurColumns]
  have ha : (schurBlock hm X).adjugate.map (eval x) = (schurBlock hm x).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hp]
  rw [schurNumerator, Matrix.map_mul, Matrix.map_mul, hl, ha]
  exact congrArg (fun Z => schurColumns hm x * (schurBlock hm x).adjugate * Zᵀ) hl

end Fawzi.B
