import Fawzi.Common
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open Matrix Metric Set Filter Topology

/-! Strict feasibility is open relative to the symmetric matrices.
A pencil is bounded if its linear part has no nonzero semidefinite direction.
Both assertions follow by compactness of the appropriate unit sphere. -/

namespace Fawzi

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem normalized_mem_sphere {x : ι → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : ι → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Positive definiteness is open in any continuous family of real symmetric matrices. -/
theorem isOpen_posDef_of_isSymm {X : Type*} [TopologicalSpace X]
    {A : X → Matrix κ κ ℝ} (hA : Continuous A) (hs : ∀ x, (A x).IsSymm) :
    IsOpen {x | (A x).PosDef} := by
  let U := {p : X × (κ → ℝ) | 0 < p.2 ⬝ᵥ (A p.1 *ᵥ p.2)}
  have ho : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_snd.dotProduct ((hA.comp continuous_fst).matrix_mulVec continuous_snd))
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hx' : (A x).PosDef := hx
  have hsub : ({x} : Set X) ×ˢ sphere (0 : κ → ℝ) 1 ⊆ U := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    change y = x at hy
    subst y
    have hv' : v ≠ 0 := by
      intro hz
      simpa [hz] using mem_sphere_zero_iff_norm.mp hv
    simpa only [U, mem_ofPred_eq, star_trivial] using hx'.dotProduct_mulVec_pos hv'
  obtain ⟨V, W, hV, _, hxV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hsub
  apply mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
  intro y hy
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hs y)) ?_
  intro v hv
  have hp : 0 < (‖v‖⁻¹ • v) ⬝ᵥ (A y *ᵥ (‖v‖⁻¹ • v)) :=
    hVW (a := (y, ‖v‖⁻¹ • v)) ⟨hy, hW (normalized_mem_sphere hv)⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hp
  have hi := inv_nonneg.mpr (norm_nonneg v)
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hi) hi

omit [Fintype κ] in
theorem continuous_affineMatrix (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) :
    Continuous (affineMatrix M L) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const)

omit [Fintype κ] in
theorem isSymm_affineMatrix {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    (hM : M.IsSymm) (hL : ∀ i, (L i).IsSymm) (x : ι → ℝ) :
    (affineMatrix M L x).IsSymm := by
  apply hM.add
  apply IsSymm.ext
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => ((hL k).smul (x k)).apply i j

theorem zero_mem_interior_spectrahedron {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm) :
    0 ∈ interior (spectrahedron M L) := by
  have ho := isOpen_posDef_of_isSymm (continuous_affineMatrix M L)
    (isSymm_affineMatrix hM.isHermitian.isSymm hL)
  have hz : (affineMatrix M L 0).PosDef := by simpa [affineMatrix] using hM
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ho.mem_nhds hz) fun x hx => PosDef.posSemidef hx)

omit [Fintype κ] in
theorem isClosed_spectrahedron (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) :
    IsClosed (spectrahedron M L) :=
  isClosed_setOfPred_posSemidef.preimage (continuous_affineMatrix M L)

omit [Fintype κ] in
/-- Compactness without a trace constraint: it suffices to exclude recession directions. -/
theorem isCompact_spectrahedron_of_no_ray (M : Matrix κ κ ℝ) {L : ι → Matrix κ κ ℝ}
    (h : ∀ x : ι → ℝ, (∑ i, x i • L i).PosSemidef → x = 0) :
    IsCompact (spectrahedron M L) := by
  let F : ℝ × (ι → ℝ) → Matrix κ κ ℝ := fun p => p.1 • M + ∑ i, p.2 i • L i
  have hc : Continuous F := (continuous_fst.smul continuous_const).add
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).smul
      continuous_const)
  have ho := (isClosed_setOfPred_posSemidef.preimage hc).isOpen_compl
  have hsub : ({0} : Set ℝ) ×ˢ sphere (0 : ι → ℝ) 1 ⊆
      (F ⁻¹' {A | A.PosSemidef})ᶜ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ hp
    change t = 0 at ht
    have hx0 : x = 0 := h x (by simpa [F, ht] using hp)
    simpa [hx0] using mem_sphere_zero_iff_norm.mp hx
  obtain ⟨V, W, hV, _, hzV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hzV (mem_singleton 0)))
  apply (isCompact_closedBall 0 δ⁻¹).of_isClosed_subset (isClosed_spectrahedron M L)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! hlt
  have hp : 0 < ‖x‖ := (inv_pos.mpr hδ).trans hlt
  have hV' : ‖x‖⁻¹ ∈ V := by
    apply hball
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_lt_of_inv_lt₀ hδ hlt
  have hW' := hW (normalized_mem_sphere (norm_pos_iff.mp hp))
  apply hVW (a := (‖x‖⁻¹, ‖x‖⁻¹ • x)) ⟨hV', hW'⟩
  have hps : (affineMatrix M L x).PosSemidef := hx
  simpa only [mem_preimage, mem_ofPred_eq, F, affineMatrix, smul_add, Finset.smul_sum,
    Pi.smul_apply, smul_eq_mul, mul_smul] using hps.smul (inv_pos.mpr hp).le

/-- Diagonal entries of a PSD matrix are nonnegative, and each zero entry on
the diagonal forces the corresponding column to vanish. -/
theorem eq_zero_of_posSemidef_trace_zero {A : Matrix κ κ ℝ} (hA : A.PosSemidef)
    (htr : A.trace = 0) : A = 0 := by
  classical
  have hd : ∀ j, A j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => A i i)
      (fun _ _ => hA.diag_nonneg)).mp htr j (Finset.mem_univ j)
  ext i j
  have hz : A *ᵥ Pi.single j (1 : ℝ) = 0 := by
    apply hA.dotProduct_mulVec_zero_iff.mp
    rw [star_trivial, single_dotProduct, mulVec_single_one, one_mul]
    exact hd j
  rw [mulVec_single_one] at hz
  exact congrFun hz i

/-- Traceless linearly independent symmetric directions and a positive definite
constant term give a compact spectrahedron with the origin in its interior. -/
theorem body_of_trace_zero {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm) (htr : ∀ i, (L i).trace = 0)
    (hli : LinearIndependent ℝ L) : Body (spectrahedron M L) := by
  refine ⟨isCompact_spectrahedron_of_no_ray M ?_, zero_mem_interior_spectrahedron hM hL⟩
  intro x hx
  have ht : (∑ i, x i • L i).trace = 0 := by simp [Matrix.trace_sum, htr]
  have hz := eq_zero_of_posSemidef_trace_zero hx ht
  exact funext (Fintype.linearIndependent_iff.mp hli x hz)

end Fawzi
