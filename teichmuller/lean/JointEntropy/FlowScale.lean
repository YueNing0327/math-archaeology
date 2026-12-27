import JointEntropy.FlowDefs

/-! Diagonal normalization changes coefficients, not the admissible
competitor class. All factors are evaluated before taking face averages. -/
noncomputable section
open MeasureTheory
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p c : ℝ} {s : Point n}

theorem scaled_positive (ha : Positive a) (p : ℝ) (hs : ∀ i, 0 < s i) :
    Positive (scaledTable a p s) :=
  fun i j => mul_pos (ha i j) (Real.rpow_pos_of_pos (div_pos (hs j) (hs i)) _)

theorem weight_scaled (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (i : Fin n) (x : Point n) :
    weight (scaledTable a p s) p i x = weight a p i (fun j => s j * x j) / s i := by
  have h₁ : weight (scaledTable a p s) p i x =
      weight a p i ((s i)⁻¹ • (fun j => s j * x j : Point n)) := by
    unfold weight
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← div_eq_inv_mul, abs_mul,
      abs_of_pos (div_pos (hs j) (hs i)), Real.mul_rpow (div_pos (hs j) (hs i)).le (abs_nonneg _),
      scaledTable, mul_assoc]
  rw [h₁, weight_smul ha.nonneg hp, abs_of_pos (inv_pos.mpr (hs i)), div_eq_inv_mul]

theorem weight_scaled_abs (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (_hc : c ≠ 0) (i : Fin n) (x : Point n) :
    weight a p i (fun j => c * s j * x j) = |c| * s i * weight (scaledTable a p s) p i x := by
  have he : (fun j => c * s j * x j) = c • (fun j => s j * x j : Point n) := by
    ext j
    exact mul_assoc _ _ _
  rw [he, weight_smul ha.nonneg hp, weight_scaled ha hp hs, mul_assoc, mul_div_cancel₀ _ (hs i).ne']

theorem boxObjective_scaled (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (t : Point n) :
    boxObjective (scaledTable a p s) p t = boxObjective a p (s * t) := by
  unfold boxObjective faceAvg
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [weight_scaled ha hp hs, integral_div, Pi.mul_apply, mul_assoc]
  rw [div_right_comm _ (s i), div_div]

theorem unit_boxObjective (a : Table n) (p : ℝ) :
    boxObjective a p 1 = ∑ i, rowMean a p i := by
  simp only [boxObjective, rowMean, Pi.one_apply, one_mul, div_one]

theorem logPath_pos (d : Point n) (t : ℝ) (i : Fin n) : 0 < logPath d t i :=
  Real.exp_pos _

theorem logPath_zero (d : Point n) : logPath d 0 = 1 := by ext; simp [logPath]

theorem boxObjective_path (ha : Positive a) (hp : 1 ≤ p) (d : Point n) (t : ℝ) :
    boxObjective a p (logPath d t) =
      ∑ i, faceAvg (-1) 1 i 1 (fun x => logRow a p i d x t) := by
  have hw (i : Fin n) (x : Point n) :
      logRow a p i d x t =
        weight a p i (fun j => logPath d t j * x j) / logPath d t i := by
    have he : (fun j => Real.exp (t * (d j - d i)) * x j) =
        (logPath d t i)⁻¹ • (fun j => logPath d t j * x j : Point n) := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, mul_sub, Real.exp_sub, div_eq_inv_mul, mul_assoc]
      rfl
    rw [logRow, he, weight_smul ha.nonneg hp, abs_of_pos (inv_pos.mpr (logPath_pos d t i)),
      div_eq_inv_mul]
  unfold boxObjective faceAvg
  simp_rw [hw, integral_div]
  exact Finset.sum_congr rfl fun _ _ => div_right_comm _ _ _

end Teichmuller

