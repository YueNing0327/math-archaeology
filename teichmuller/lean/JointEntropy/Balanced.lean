import Mathlib.Analysis.Convex.Birkhoff

/-! A balanced nonnegative flow can be tested against permutation covers.
Pad the diagonal to constant row and column sums, then use Birkhoff's
theorem. No strictly positive entry, loop cost or ordering is required. -/

noncomputable section
open Finset Matrix

namespace JointEntropy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private def flowCost (c : V → V → ℝ) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ i, ∑ j, M i j * c i j
  map_add' M N := by simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' a M := by simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, mul_sum]

private theorem flowCost_perm (c : V → V → ℝ) (σ : Equiv.Perm V) :
    flowCost c (σ.permMatrix ℝ) = ∑ i, c i (σ i) := by
  change (∑ i, ∑ j, σ.permMatrix ℝ i j * c i j) = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ite_mul]

/-- Directed flow with equal outgoing and incoming mass at each vertex.
A permutation consists of disjoint cycles, so no enumeration of cycles is
needed if their costs have been bounded simultaneously. -/
theorem balanced_of_perm (w c : V → V → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i)
    (hdiag : ∀ i, c i i = 0)
    (hperm : ∀ σ : Equiv.Perm V, 0 ≤ ∑ i, c i (σ i)) :
    0 ≤ ∑ i, ∑ j, w i j * c i j := by
  let row (i : V) := ∑ j, w i j
  let s := ∑ i, row i
  have hr (i : V) : 0 ≤ row i := sum_nonneg fun j _ => hw i j
  have hs : 0 ≤ s := sum_nonneg fun i _ => hr i
  have hslack (i : V) : 0 ≤ s - row i :=
    sub_nonneg.mpr (single_le_sum (fun k _ => hr k) (mem_univ i))
  let M : Matrix V V ℝ := Matrix.of fun i j => w i j + if i = j then s - row i else 0
  have hM : ∃ N ∈ doublyStochastic ℝ V, M = s • N := by
    rw [exists_mem_doublyStochastic_eq_smul_iff hs]
    refine ⟨fun i j => add_nonneg (hw i j) (ite_nonneg (hslack i) le_rfl), ?_, ?_⟩
    · intro i
      simp [M, sum_add_distrib, row]
    · intro j
      simp [M, sum_add_distrib, ← hbal j, row]
  have hpadding : flowCost c M = ∑ i, ∑ j, w i j * c i j := by
    change (∑ i, ∑ j, M i j * c i j) = _
    simp [M, add_mul, ite_mul, sum_add_distrib, hdiag]
  obtain ⟨N, hN, heq⟩ := hM
  obtain ⟨a, ha, _, hdecomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hN
  rw [← hpadding, heq, ← hdecomp, map_smul, smul_eq_mul, map_sum]
  refine mul_nonneg hs (sum_nonneg fun σ _ => ?_)
  rw [map_smul, smul_eq_mul, flowCost_perm]
  exact mul_nonneg (ha σ) (hperm σ)

end JointEntropy

