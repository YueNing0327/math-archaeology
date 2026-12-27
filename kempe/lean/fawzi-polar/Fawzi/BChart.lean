import Fawzi.BReal
import Fawzi.Body

/-! Exterior equations of Tᵀ M(x) T. -/

noncomputable section
namespace Fawzi.B
open Matrix Filter Topology

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}

omit [Fintype κ] in
theorem sum_isSymm (hL : ∀ i, (L i).IsSymm) (x : ι → ℝ) :
    (∑ i, x i • L i).IsSymm := by
  unfold Matrix.IsSymm
  simp only [transpose_sum, transpose_smul, fun i => (hL i).eq]

theorem cong_isSymm {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) (T : Matrix κ κ ℝ) :
    (Tᵀ * Z * T).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, hZ.eq, transpose_transpose, Matrix.mul_assoc]

def readEntries (e : ι → κ × κ) (Z : Matrix κ κ ℝ) : ι → ℝ :=
  fun i => Z (e i).1 (e i).2

def systemMatrix (L : ι → Matrix κ κ ℝ) (e : ι → κ × κ) (T : Matrix κ κ ℝ) :
    Matrix ι ι ℝ := Matrix.of fun i j => readEntries e (Tᵀ * L j * T) i

theorem systemMatrix_mulVec (L : ι → Matrix κ κ ℝ) (e : ι → κ × κ)
    (T : Matrix κ κ ℝ) (x : ι → ℝ) :
    systemMatrix L e T *ᵥ x = readEntries e (Tᵀ * (∑ i, x i • L i) * T) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, systemMatrix, readEntries, Matrix.of_apply,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem sys_eq_iff (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) (e : ι → κ × κ)
    (T : Matrix κ κ ℝ) (x : ι → ℝ) :
    systemMatrix L e T *ᵥ x = -readEntries e (Tᵀ * M * T) ↔
    readEntries e (Tᵀ * affineMatrix M L x * T) = 0 := by
  rw [systemMatrix_mulVec, affineMatrix, Matrix.mul_add, Matrix.add_mul, eq_neg_iff_add_eq_zero,
    add_comm]
  rfl

omit [Fintype ι] in
theorem continuous_systemMatrix (L : ι → Matrix κ κ ℝ) (e : ι → κ × κ) :
    Continuous (systemMatrix L e) := by
  refine continuous_matrix fun i j => ?_
  exact ((continuous_id.matrix_transpose.matrix_mul
    (continuous_const (y := L j))).matrix_mul continuous_id).matrix_elem (e i).1 (e i).2

omit [Fintype ι] in
theorem continuous_read_cong (M : Matrix κ κ ℝ) (e : ι → κ × κ) :
    Continuous (fun T : Matrix κ κ ℝ => readEntries e (Tᵀ * M * T)) := by
  refine continuous_pi fun i => ?_
  exact ((continuous_id.matrix_transpose.matrix_mul
    (continuous_const (y := M))).matrix_mul continuous_id).matrix_elem (e i).1 (e i).2

variable [DecidableEq ι]

def systemSolution (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) (e : ι → κ × κ)
    (T : Matrix κ κ ℝ) : ι → ℝ :=
  (systemMatrix L e T)⁻¹ *ᵥ -readEntries e (Tᵀ * M * T)

theorem systemSolution_iff {e : ι → κ × κ} {T : Matrix κ κ ℝ}
    (hu : IsUnit (systemMatrix L e T).det) (x : ι → ℝ) :
    x = systemSolution M L e T ↔ readEntries e (Tᵀ * affineMatrix M L x * T) = 0 := by
  rw [← sys_eq_iff]
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  rw [← hi.eq_iff, systemSolution, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]

theorem continuousAt_systemSolution (M : Matrix κ κ ℝ) {e : ι → κ × κ}
    {T : Matrix κ κ ℝ} (hu : (systemMatrix L e T).det ≠ 0) :
    ContinuousAt (systemSolution M L e) T := by
  have hc : ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) (systemMatrix L e T) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu
  have hmv : Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hmv.continuousAt.comp (f := fun B => ((systemMatrix L e B)⁻¹, -readEntries e (Bᵀ * M * B)))
    ((hc.comp (continuous_systemMatrix L e).continuousAt).prodMk_nhds
      (continuous_read_cong M e).neg.continuousAt)

variable [DecidableEq κ]

theorem det_sys_ne_zero {e : ι → κ × κ}
    (h : ∀ x : ι → ℝ, readEntries e (∑ i, x i • L i) = 0 → x = 0) :
    (systemMatrix L e 1).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  apply sub_eq_zero.mp
  apply h
  have hs : systemMatrix L e 1 *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  rwa [systemMatrix_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hs

end Fawzi.B
