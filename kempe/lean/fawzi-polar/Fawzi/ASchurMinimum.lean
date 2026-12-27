import Fawzi.ALocal
import Fawzi.ASchur
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Local optimality in the full matrix space, for linear off-diagonal data
and an arbitrary multiple of a square in the cost. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace Fawzi.A

variable {ν : Type} [Fintype ν]

theorem norm_le_trace_psd {Y : Matrix ν ν ℝ} (h : Y.PosSemidef) : ‖Y‖ ≤ Y.trace := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  let B : Matrix ν (Fin m) ℝ := Matrix.of fun i j => v j i
  have he : Y = B * Bᵀ := by
    rw [hv]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec, Function.swap, B]
  rw [he, trace_gram]
  calc
    _ ≤ ‖B‖ * ‖Bᵀ‖ := Matrix.frobenius_norm_mul _ _
    _ = ∑ i, ∑ j, (B i j)^2 := by
      rw [frobenius_norm_transpose, ← sq, frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

variable [DecidableEq ν]

/-- The strict derivative of the Schur residual at zero is projection to Y. -/
theorem schur_strictFDerivAt (X : ℝ × Matrix ν ν ℝ →L[ℝ] Matrix ν ν ℝ) :
    HasStrictFDerivAt (fun p : ℝ × Matrix ν ν ℝ =>
      p.2 - X p * (1 + p.2)⁻¹ * X p) (.snd ℝ ℝ (Matrix ν ν ℝ)) 0 := by
  have hs : HasStrictFDerivAt (@Prod.snd ℝ (Matrix ν ν ℝ)) (.snd ℝ ℝ (Matrix ν ν ℝ)) 0 :=
    hasStrictFDerivAt_snd
  have hi : HasStrictFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ν ν ℝ) 1 1))
      ((1 : Matrix ν ν ℝ) + (0 : ℝ × Matrix ν ν ℝ).2) := by
    simpa using hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ν ν ℝ)ˣ)
  have hd := hi.comp (f := fun y : ℝ × Matrix ν ν ℝ => 1 + y.2) 0 (hs.const_add 1)
  have hm := (X.hasStrictFDerivAt.mul' hd).mul' X.hasStrictFDerivAt
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  convert! hs.sub hm using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [Pi.mul_apply, map_zero, Matrix.zero_mul, MulOpposite.op_zero, zero_smul,
    add_zero]
  change y.2 = y.2 - 0 * X y
  simp

omit [DecidableEq ν] in
theorem trace_square_strictFDerivAt (z : Matrix ν ν ℝ →L[ℝ] ℝ) (c : ℝ) :
    HasStrictFDerivAt (fun Y : Matrix ν ν ℝ => Y.trace / 2 + c * (z Y)^2)
      ((1 / 2 : ℝ) • (traceLinearMap ν ℝ ℝ).toContinuousLinearMap) 0 := by
  have hz : HasStrictFDerivAt z z 0 := z.hasStrictFDerivAt
  have ht := (traceLinearMap ν ℝ ℝ).toContinuousLinearMap.hasStrictFDerivAt
    (x := (0 : Matrix ν ν ℝ))
  have hd : HasStrictFDerivAt (fun x => z x * z x) (0 : Matrix ν ν ℝ →L[ℝ] ℝ) 0 := by
    convert! hz.mul hz using 1
    apply ContinuousLinearMap.ext
    intro y
    change (0:ℝ) = z 0 * z y + z 0 * z y
    simp
  have h := (ht.const_smul (1 / 2 : ℝ)).add (hd.const_smul c)
  convert! h using 1
  · funext y
    change y.trace / 2 + c * (z y)^2 = 1 / 2 * y.trace + c * (z y * z y)
    ring
  · apply ContinuousLinearMap.ext
    intro y
    change 1 / 2 * y.trace = 1 / 2 * y.trace + c * 0
    ring







/-- The local Schur minimum controls every nearby feasible point. The price of
a nonzero residual is at least one quarter of its trace, exactly as in (6). -/
theorem schur_minimum (X : ℝ × Matrix ν ν ℝ →L[ℝ] Matrix ν ν ℝ)
    (z : Matrix ν ν ℝ →L[ℝ] ℝ) (c : ℝ) :
    ∃ φ : ℝ → Matrix ν ν ℝ, φ 0 = 0 ∧ Tendsto φ (𝓝 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ),
        φ x = X (x, φ x) * (1 + φ x)⁻¹ * X (x, φ x)) ∧
      (∀ᶠ p : ℝ × Matrix ν ν ℝ in 𝓝 0, let Y := p.2
        let R := Y - X p * (1 + Y)⁻¹ * X p
        R.PosSemidef → (φ p.1).trace / 2 + c * z (φ p.1)^2 + R.trace / 4 ≤
          Y.trace / 2 + c * z Y^2) := by
  let L := (1 / 2 : ℝ) • (traceLinearMap ν ℝ ℝ).toContinuousLinearMap
  have hb : ∀ Y ∈ {M : Matrix ν ν ℝ | M.PosSemidef}, 2 * (1 / 4 : ℝ) * ‖Y‖ ≤ L Y := by
    intro Y hY
    change _ ≤ 1 / 2 * Y.trace
    linarith [norm_le_trace_psd hY]
  obtain ⟨φ, hφ0, ht, hφ, hmin⟩ := residual_minimum
    (by norm_num : 0 < (1 / 4 : ℝ)) hb (by simp)
    (schur_strictFDerivAt X) (trace_square_strictFDerivAt z c)
  refine ⟨φ, hφ0, ht, ?_, ?_⟩
  · filter_upwards [hφ] with x hx
    exact sub_eq_zero.mp hx
  · filter_upwards [hmin] with p hp
    intro Y R hr
    have h := hp hr
    change _ + 1 / 2 * R.trace / 2 ≤ _ at h
    rw [show 1 / 2 * R.trace / 2 = R.trace / 4 by ring] at h
    exact h

end Fawzi.A
