import Fawzi.BChart
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace Fawzi.B
open Matrix Filter Topology

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}

theorem rank_sum_le (A B : Matrix κ κ ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, (Matrix.add_mulVec _ _ _).symm⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable [DecidableEq κ] {U U₀ : Matrix κ ν ℝ}

theorem rank_ge_of_augmented {A : Matrix κ κ ℝ} (hp : (A + U * Uᵀ).PosDef) :
    Fintype.card κ ≤ Fintype.card ν + A.rank := by
  have hr := rank_sum_le A (U * Uᵀ)
  rw [Matrix.rank_of_isUnit _ hp.isUnit, add_comm] at hr
  exact hr.trans (Nat.add_le_add_right ((rank_mul_le_left U Uᵀ).trans U.rank_le_card_width) _)

theorem psd_of_augmented {A : Matrix κ κ ℝ} (hs : A.IsSymm)
    (hp : (A + U * Uᵀ).PosDef) (hz : A * U = 0) : A.PosSemidef := by
  let Y := A + U * Uᵀ
  have hY : Y.PosDef := hp
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  have h1 : A * Y = A * A := by
    dsimp [Y]
    rw [Matrix.mul_add, ← Matrix.mul_assoc A U, hz,
      Matrix.zero_mul, add_zero]
  have h2 : Y * A = A * A := by
    have he := congrArg Matrix.transpose h1
    rwa [transpose_mul, transpose_mul A, hs.eq, hY.isHermitian.isSymm.eq] at he
  have he : Y * (A * Y⁻¹ * A) = Y * A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, ← h1, Matrix.mul_assoc A Y,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, h1]
  have he' := congrArg (fun B => Y⁻¹ * B) he
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at he'
  have h := hY.inv.posSemidef.conjTranspose_mul_mul_same A
  rwa [conjTranspose_eq_transpose_of_trivial, hs.eq, he'] at h

def moveFrame (U₀ U : Matrix κ ν ℝ) : Matrix κ κ ℝ :=
  1 + (U - U₀) * U₀ᵀ

omit [Fintype κ] in
theorem continuous_moveFrame (U₀ : Matrix κ ν ℝ) : Continuous (moveFrame U₀) :=
  continuous_const.add ((continuous_id.sub continuous_const).matrix_mul continuous_const)

omit [Fintype κ] in
theorem moveFrame_base (U₀ : Matrix κ ν ℝ) : moveFrame U₀ U₀ = 1 := by
  simp [moveFrame]

theorem moveFrame_mul [DecidableEq ν] (ho : U₀ᵀ * U₀ = 1) (U : Matrix κ ν ℝ) :
    moveFrame U₀ U * U₀ = U := by
  rw [moveFrame, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, ho, Matrix.mul_one,
    add_sub_cancel]

variable {e : ι → κ × κ} {T : Matrix κ κ ℝ}

omit [Fintype ι] [Fintype ν] in
theorem annihilator_iff (he : ∀ Z : Matrix κ κ ℝ, Z.IsSymm →
    (readEntries e Z = 0 ↔ Z * U₀ = 0)) (ht : IsUnit T.det) (htU : T * U₀ = U)
    {A : Matrix κ κ ℝ} (hA : A.IsSymm) :
    readEntries e (Tᵀ * A * T) = 0 ↔ A * U = 0 := by
  rw [he _ (cong_isSymm hA T), Matrix.mul_assoc, htU, Matrix.mul_assoc]
  constructor
  · intro h
    have hu : IsUnit Tᵀ.det := by rwa [det_transpose]
    rw [← Matrix.one_mul (A * U), ← Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_assoc, h, Matrix.mul_zero]
  · intro h
    rw [h, Matrix.mul_zero]

variable [DecidableEq ι]

omit [Fintype ν] in
theorem homogeneous_unique (hL : ∀ i, (L i).IsSymm)
    (he : ∀ Z : Matrix κ κ ℝ, Z.IsSymm → (readEntries e Z = 0 ↔ Z * U₀ = 0))
    (ht : IsUnit T.det) (htU : T * U₀ = U)
    (hu : IsUnit (systemMatrix L e T).det) {x : ι → ℝ}
    (hz : (∑ i, x i • L i) * U = 0) : x = 0 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  rw [Matrix.mulVec_zero, systemMatrix_mulVec, annihilator_iff he ht htU (sum_isSymm hL x)]
  exact hz

omit [Fintype ν] in
theorem unique_annihilator (hL : ∀ i, (L i).IsSymm)
    (he : ∀ Z : Matrix κ κ ℝ, Z.IsSymm → (readEntries e Z = 0 ↔ Z * U₀ = 0))
    (ht : IsUnit T.det) (htU : T * U₀ = U)
    (hu : IsUnit (systemMatrix L e T).det) {x : ι → ℝ}
    (hz : affineMatrix M L x * U = 0)
    (t : ℝ) (y : ι → ℝ)
    (ha : (t • M + ∑ i, y i • L i) * U = 0) : t • M + ∑ i, y i • L i = t • affineMatrix M L x := by
  have hsub : (∑ i, (y - t • x) i • L i) =
      (t • M + ∑ i, y i • L i) - t • affineMatrix M L x := by
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum, affineMatrix, smul_add, add_sub_add_left_eq_sub]
  have hx : y - t • x = 0 := by
    apply homogeneous_unique hL he ht htU hu
    rw [hsub, Matrix.sub_mul, Matrix.smul_mul, hz, smul_zero, ha, sub_self]
  apply sub_eq_zero.mp
  rw [← hsub, hx]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem open_augmented (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm) :
    IsOpen {p : (ι → ℝ) × Matrix κ ν ℝ | (affineMatrix M L p.1 + p.2 * p.2ᵀ).PosDef} := by
  apply isOpen_posDef_of_isSymm (A := fun p : (ι → ℝ) × Matrix κ ν ℝ =>
    affineMatrix M L p.1 + p.2 * p.2ᵀ)
  · exact ((continuous_affineMatrix M L).comp continuous_fst).add
      (continuous_snd.matrix_mul continuous_snd.matrix_transpose)
  · intro p
    apply (isSymm_affineMatrix hM hL p.1).add
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose]

variable [DecidableEq ν] [Nonempty ν]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem gram_trace_eventually (hM : M.PosDef) (ho : U₀ᵀ * U₀ = 1) :
    ∀ᶠ U in 𝓝 U₀, 0 < trace (M * (U * Uᵀ)) := by
  have hc : Continuous (fun U : Matrix κ ν ℝ => trace (M * (U * Uᵀ))) :=
    (continuous_const.matrix_mul
      (continuous_id.matrix_mul continuous_id.matrix_transpose)).matrix_trace
  have hi : Function.Injective U₀.mulVec :=
    Function.LeftInverse.injective (g := U₀ᵀ.mulVec) (fun v => by
      rw [mulVec_mulVec, ho, one_mulVec])
  have hp := (hM.conjTranspose_mul_mul_same hi).trace_pos
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc] at hp
  exact hc.continuousAt.eventually (lt_mem_nhds hp)

omit [DecidableEq ι] [DecidableEq κ] in
/-- A genuine Euclidean neighborhood in all m*q entries of U. -/
theorem real_open_patch (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm)
    (ho : U₀ᵀ * U₀ = 1)
    (he : ∀ Z : Matrix κ κ ℝ, Z.IsSymm → (readEntries e Z = 0 ↔ Z * U₀ = 0))
    (hlin : ∀ x : ι → ℝ, readEntries e (∑ i, x i • L i) = 0 → x = 0)
    {x₀ : ι → ℝ} (hz₀ : affineMatrix M L x₀ * U₀ = 0)
    (hp₀ : (affineMatrix M L x₀ + U₀ * U₀ᵀ).PosDef) :
    ∀ᶠ U in 𝓝 U₀, 0 < trace (M * (U * Uᵀ)) ∧
      polarPoint M L (U * Uᵀ) ∈ frontier (polar (spectrahedron M L)) ∧
      ∃ X : Matrix κ κ ℝ, Fintype.card κ ≤ Fintype.card ν + X.rank ∧
        ∀ (t : ℝ) (y : ι → ℝ), (t • M + ∑ i, y i • L i) * U = 0 →
          t • M + ∑ i, y i • L i = t • X := by
  classical
  let T := moveFrame U₀
  have hc : Continuous T := continuous_moveFrame U₀
  have h1 : T U₀ = 1 := moveFrame_base U₀
  have hv : (systemMatrix L e (T U₀)).det ≠ 0 := h1.symm ▸ det_sys_ne_zero hlin
  have heT : ∀ᶠ U in 𝓝 U₀, (T U).det ≠ 0 :=
    hc.matrix_det.continuousAt.eventually_ne (by rw [h1, Matrix.det_one]; exact one_ne_zero)
  have heS : ∀ᶠ U in 𝓝 U₀, (systemMatrix L e (T U)).det ≠ 0 :=
    ((continuous_systemMatrix L e).comp hc).matrix_det.continuousAt.eventually_ne hv
  let x := fun U => systemSolution M L e (T U)
  have hsm := hM.isHermitian.isSymm
  have hbase : x U₀ = x₀ := by
    symm
    apply (systemSolution_iff (isUnit_iff_ne_zero.mpr hv) _).mpr
    rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one,
      he _ (isSymm_affineMatrix hsm hL _)]
    exact hz₀
  have hcont : ContinuousAt x U₀ :=
    (continuousAt_systemSolution M hv).comp hc.continuousAt
  have hau : ∀ᶠ U in 𝓝 U₀, (affineMatrix M L (x U) + U * Uᵀ).PosDef := by
    have ht : Tendsto (fun U => (x U, U)) (𝓝 U₀) (𝓝 (x U₀, U₀)) :=
      hcont.prodMk_nhds tendsto_id
    rw [hbase] at ht
    exact ht ((open_augmented hsm hL).mem_nhds hp₀)
  filter_upwards [heT, heS, hau, gram_trace_eventually hM ho] with U ht hu hp htr
  have ht' := isUnit_iff_ne_zero.mpr ht
  have hu' := isUnit_iff_ne_zero.mpr hu
  have hTU : T U * U₀ = U := moveFrame_mul ho U
  have hs := isSymm_affineMatrix hsm hL (x U)
  have hz : affineMatrix M L (x U) * U = 0 :=
    (annihilator_iff he ht' hTU hs).mp ((systemSolution_iff hu' (x U)).mp rfl)
  exact ⟨htr, gram_frontier_of_contact (psd_of_augmented hs hp hz) hz htr,
    affineMatrix M L (x U), rank_ge_of_augmented hp, unique_annihilator hL he ht' hTU hu' hz⟩

end Fawzi.B
