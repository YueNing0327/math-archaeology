import Fawzi.Support
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! A Gram image is on the actual polar boundary when a *feasible* LMI matrix
annihilates it. Merely being a Gram image would only give polar membership. -/

noncomputable section
namespace Fawzi.B
open Matrix

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}

def polarPoint (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) (Y : Matrix κ κ ℝ) : ι → ℝ :=
  fun i => -trace (L i * Y) / trace (M * Y)

theorem trace_affine_polar (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ)
    (x : ι → ℝ) (Y : Matrix κ κ ℝ) (hp : 0 < trace (M * Y)) :
    trace (affineMatrix M L x * Y) = trace (M * Y) * (1 - dotProduct (polarPoint M L Y) x) := by
  simp only [affineMatrix, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul,
    trace_add, trace_sum, trace_smul, smul_eq_mul, dotProduct, polarPoint]
  rw [mul_sub, mul_one, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne', neg_mul, neg_neg, mul_comm]

theorem gram_frontier_of_contact {U : Matrix κ ν ℝ} {x : ι → ℝ}
    (hx : (affineMatrix M L x).PosSemidef) (hz : affineMatrix M L x * U = 0)
    (hp : 0 < trace (M * (U * Uᵀ))) :
    polarPoint M L (U * Uᵀ) ∈ frontier (polar (spectrahedron M L)) := by
  refine frontier_polar_of_contact ?_ (show x ∈ spectrahedron M L from hx) ?_
  · intro v hv
    change (affineMatrix M L v).PosSemidef at hv
    have hn := (hv.conjTranspose_mul_mul_same U).trace_nonneg
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, trace_affine_polar _ _ _ _ hp] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)
  · have he := trace_affine_polar M L x _ hp
    rw [← Matrix.mul_assoc, hz, Matrix.zero_mul, trace_zero, eq_comm, mul_eq_zero] at he
    exact (sub_eq_zero.mp (he.resolve_left hp.ne')).symm

end Fawzi.B
