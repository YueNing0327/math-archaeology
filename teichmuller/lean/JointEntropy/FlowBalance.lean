import JointEntropy.LogAverage
import JointEntropy.FlowScale

/-! First variation of the true centered-box objective. All marginals
are integrated on the actual signed unit faces. No stationary table is
assumed when choosing a minimizing box. -/
open MeasureTheory Set
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p : ℝ} {s : Point n}

theorem sum_flow_diff (w : Table n) (d : Point n) :
    (∑ i, ∑ j, w i j * (d j - d i)) =
      ∑ j, ((∑ i, w i j) - ∑ i, w j i) * d j := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem boxObjective_deriv (ha : Positive a) (hp : 1 ≤ p) (d : Point n) :
    HasDerivAt (fun t => boxObjective a p (logPath d t))
      (∑ j, ((∑ i, marginal a p i j) - ∑ i, marginal a p j i) * d j) 0 := by
  simp_rw [boxObjective_path ha hp, ← sum_flow_diff]
  exact HasDerivAt.fun_sum fun i _ => logAverage_deriv ha hp i d

theorem unit_min_balance (ha : Positive a) (hp : 1 ≤ p)
    (hmin : ∀ t : Point n, (∀ i, 0 < t i) → boxObjective a p 1 ≤ boxObjective a p t) :
    InBalance a p := by
  intro k
  let d : Point n := Pi.single k 1
  have hm : IsLocalMin (fun t => boxObjective a p (logPath d t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [logPath_zero] using hmin _ (logPath_pos d t)
  have he := hm.hasDerivAt_eq_zero (boxObjective_deriv ha hp d)
  simp [d, Pi.single_apply, mul_ite] at he
  exact (sub_eq_zero.mp he).symm

theorem row_support (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d : Point n) :
    rowMean a p i + (∑ j, marginal a p i j * (d j-d i)) ≤
      faceAvg (-1) 1 i 1 (fun x => logRow a p i d x 1) := by
  have hw : Integrable (weight a p i) (boxFace (-1) 1 i 1) :=
    boxFace_weight_integrable hp i (by change (1 : ℝ) ∈ Icc (-1) 1; norm_num)
  have hs := logSlope_integrable ha hp i d
  rw [← logSlope_avg ha hp i d, rowMean, faceAvg, faceAvg, faceAvg, ← add_div,
    ← integral_add hw hs]
  refine div_le_div_of_nonneg_right
    (integral_mono_ae (hw.add hs) (logRow_face_integrable a hp i d 1) ?_) measureReal_nonneg
  filter_upwards [boxFace_ae_eq (-1) 1 i 1] with x hx
  simpa only [logRow_zero, mul_one] using logRow_support ha hp i d x hx 1

theorem InBalance.unit_min (hb : InBalance a p) (ha : Positive a) (hp : 1 ≤ p)
    (s : Point n) (hs : ∀ i, 0 < s i) : boxObjective a p 1 ≤ boxObjective a p s := by
  let d : Point n := fun j => Real.log (s j)
  have hpath : logPath d 1 = s := by
    ext j
    exact (congrArg Real.exp (one_mul (d j))).trans (Real.exp_log (hs j))
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => row_support ha hp i d
  rw [Finset.sum_add_distrib, sum_flow_diff, ← boxObjective_path ha hp, hpath] at h
  have he (j : Fin n) : (∑ i, marginal a p i j) - ∑ i, marginal a p j i = 0 :=
    sub_eq_zero.mpr (hb j).symm
  simpa only [he, zero_mul, Finset.sum_const_zero, add_zero, unit_boxObjective] using h

/-- Stationarity is also sufficient, with no strict convexity assumption. -/
theorem box_min_iff_balance (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i) :
    (∀ t : Point n, (∀ i, 0 < t i) → boxObjective a p s ≤ boxObjective a p t) ↔
      InBalance (scaledTable a p s) p := by
  have hb := scaled_positive ha p hs
  constructor
  · intro hmin
    apply unit_min_balance hb hp
    intro t ht
    rw [boxObjective_scaled ha hp hs, mul_one, boxObjective_scaled ha hp hs]
    exact hmin _ (fun i => mul_pos (hs i) (ht i))
  · intro hbal t ht
    have hm := hbal.unit_min hb hp (t / s) (fun i => div_pos (ht i) (hs i))
    have he : s * (t / s) = t := by ext i; exact mul_div_cancel₀ _ (hs i).ne'
    rwa [boxObjective_scaled ha hp hs, mul_one, boxObjective_scaled ha hp hs, he] at hm

theorem exists_balanced_scale [NeZero n] (ha : Positive a) (hp : 1 ≤ p) :
    ∃ s : Point n, (∀ i, 0 < s i) ∧ s 0 = 1 ∧ InBalance (scaledTable a p s) p := by
  obtain ⟨s, hs, hs0, hmin⟩ := boxObjective_min ha hp
  exact ⟨s, hs, hs0, (box_min_iff_balance ha hp hs).mp hmin⟩

end Teichmuller

