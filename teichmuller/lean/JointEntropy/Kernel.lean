import JointEntropy.Problem
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Compact cutoffs and unit-mass smoothing kernels for the actual sup norm
on Point n. Finite dimensionality suffices; no inner product is assumed. -/
open MeasureTheory Set
namespace Teichmuller

theorem exists_unit_cutoff (n : ℕ) :
    ∃ η : Point n → ℝ, ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
      (∀ x, η x ∈ Icc (0:ℝ) 1) ∧ η 0 = 1 := by
  let b : ContDiffBump (0 : Point n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun _ => ⟨b.nonneg, b.le_one⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)⟩

theorem exists_smoothing_kernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : Point n → ℝ, ContDiff ℝ 1 κ ∧ HasCompactSupport κ ∧
      (∀ z, 0 ≤ κ z) ∧ (∫ z, κ z) = 1 ∧
      Function.support κ ⊆ Metric.ball (0 : Point n) ε := by
  let b : ContDiffBump (0 : Point n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, b.support_normed_eq.subset⟩

end Teichmuller
