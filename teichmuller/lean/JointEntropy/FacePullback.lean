import JointEntropy.FlowScale

noncomputable section
open Set Function
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p : ℝ} {u : Point n → ℝ} {s : Point n} {c : ℝ}

private def diagonalMap (s : Point n) (c : ℝ) : Point n →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun j => (c * s j) • ContinuousLinearMap.proj j

theorem facePullback_contDiff (hd : ContDiff ℝ 1 u) (s : Point n) (c : ℝ) :
    ContDiff ℝ 1 (fun y : Point n => u (fun j => c * s j * y j)) :=
  hd.comp (diagonalMap s c).contDiff

theorem direction_pullback (hd : ContDiff ℝ 1 u)
    (s : Point n) (c : ℝ) (i : Fin n) (x : Point n) :
    direction (fun y => u (fun j => c * s j * y j)) i x =
      c * s i * direction u i (fun j => c * s j * x j) := by
  let L := diagonalMap s c
  have he : L (Pi.single i 1) = (c * s i) • (Pi.single i 1 : Point n) := by
    ext j
    change c * s j * (Pi.single i 1 : Point n) j = c * s i * (Pi.single i 1 : Point n) j
    by_cases h : j = i
    · rw [h]
    · simp [h]
  change fderiv ℝ (u ∘ L) x (Pi.single i 1) = c * s i * fderiv ℝ u (L x) (Pi.single i 1)
  rw [fderiv_comp x ((hd.differentiable one_ne_zero) _) L.differentiableAt,
    L.fderiv, ContinuousLinearMap.comp_apply, he, map_smul, smul_eq_mul]

private theorem pull_update (s : Point n) (c : ℝ) (x : Point n) (i : Fin n) (v : ℝ) :
    (fun j => c * s j * (update x i v) j) = update (fun j => c * s j * x j) i (c * s i * v) := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- The two powers of the dilation in the radial term cancel.
The weight may itself vanish, so only the dilation enters rpow_add. -/
theorem radial_pullback (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hc : c ≠ 0) (i : Fin n) (x : Point n) :
    radial (scaledTable a p s) p i x = radial a p i (fun j => c * s j * x j) := by
  have hpos := mul_pos (abs_pos.mpr hc) (hs i)
  have hd : scaledTable a p s i i = a i i := by
    rw [scaledTable, div_self (hs i).ne', Real.one_rpow, mul_one]
  have he : (|c| * s i) ^ (p - 1) * (|c| * s i) ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hpos, show (p-1)+(1-p) = 0 by ring, Real.rpow_zero]
  rw [radial, radial, hd, weight_scaled_abs ha hp hs hc, abs_mul, abs_mul, abs_of_pos (hs i),
    Real.mul_rpow hpos.le (abs_nonneg _), Real.mul_rpow hpos.le
      (weight_nonneg (scaled_positive ha p hs).nonneg p i x)]
  linear_combination -a i i * |x i|^(p-1) * (weight (scaledTable a p s) p i x)^(1-p) * he

theorem variationTerm_pullback (ha : Positive a) (hp : 1 ≤ p)
    (hd : ContDiff ℝ 1 u) (hs : ∀ i, 0 < s i)
    (hc : c ≠ 0) (i : Fin n) (x : Point n) :
    variationTerm (scaledTable a p s) p (fun y => u (fun j => c * s j * y j)) i x =
      variationTerm a p u i (fun j => c * s j * x j) := by
  rw [variationTerm, variationTerm, direction_pullback hd, abs_mul, abs_mul, abs_of_pos (hs i),
    weight_scaled_abs ha hp hs hc]
  ring

/-- For negative c the two wall values exchange roles. -/
theorem boundaryPair_pullback (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hc : c ≠ 0) (u : Point n → ℝ) (i : Fin n) (x : Point n) :
    boundaryPair a p u i (fun j => c * s j * x j) (|c| * s i) =
      |c| * s i * boundaryPair (scaledTable a p s) p
        (fun y => u (fun j => c * s j * y j)) i x 1 := by
  let y : Point n := fun j => c * s j * x j
  let w (r : ℝ) := weight a p i (update y i r) * u (update y i r)
  have hw (v : ℝ) :
      w (c*s i*v) = |c| * s i*(weight (scaledTable a p s) p i (update x i v) *
        u (fun j => c * s j * update x i v j)) := by
    unfold w y
    rw [← pull_update, weight_scaled_abs ha hp hs hc, mul_assoc (|c| * s i)]
  change w (-(|c| * s i)) + w (|c| * s i) = _
  rw [boundaryPair, mul_add, ← hw, ← hw, mul_neg_one, mul_one]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [abs_of_neg h, neg_mul, neg_neg, add_comm]
  · rw [abs_of_pos h]

theorem faceTerm_pullback (ha : Positive a) (hp : 1 ≤ p)
    (hd : ContDiff ℝ 1 u) (hs : ∀ i, 0 < s i) (k : Fin n) {t : ℝ} (ht : t ≠ 0)
    (i : Fin n) (x : Point n) :
    faceTerm (scaledTable a p s) p 1 (fun y => u (fun j => (t / s k) * s j * y j)) k 1 i x =
      faceTerm a p s u k t i (fun j => (t / s k) * s j * x j) := by
  have hc := div_ne_zero ht (hs k).ne'
  unfold faceTerm
  by_cases hi : i = k
  · rw [ite_eq_left hi, ite_eq_left hi, radial_pullback ha hp hs hc]
  · have hs1 : faceSize 1 k 1 i = 1 := by simp [faceSize]
    have ht' : faceSize s k t i = |t / s k| * s i := by
      rw [faceSize, Pi.smul_apply, smul_eq_mul, abs_div, abs_of_pos (hs k)]
    rw [ite_eq_right hi, ite_eq_right hi, variationTerm_pullback ha hp hd hs hc,
      hs1, ht', boundaryPair_pullback ha hp hs hc]
    have hpos := mul_pos (abs_pos.mpr hc) (hs i)
    rw [mul_comm 2 (|t / s k| * s i), mul_div_mul_left _ _ hpos.ne', mul_one]

end Teichmuller
