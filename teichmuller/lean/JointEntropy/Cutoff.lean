import JointEntropy.Weights
import JointEntropy.Kernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p C : ℝ} {u η : Point n → ℝ}

private def cutTest (η u : Point n → ℝ) (k : ℝ) (x : Point n) : ℝ :=
  η (k • x) * u x

private theorem cut_contDiff (hη : ContDiff ℝ 1 η) (hd : ContDiff ℝ 1 u) (k : ℝ) :
    ContDiff ℝ 1 (cutTest η u k) :=
  (hη.comp (contDiff_id.const_smul k)).mul hd

private theorem cut_support (hs : HasCompactSupport η) (u : Point n → ℝ)
    {k : ℝ} (hk : k ≠ 0) : HasCompactSupport (cutTest η u k) :=
  (hs.comp_homeomorph (Homeomorph.smulOfNeZero k hk)).mul_right (f' := u)

private theorem cut_fderiv (hη : ContDiff ℝ 1 η) (hd : ContDiff ℝ 1 u)
    (k : ℝ) (x v : Point n) :
    fderiv ℝ (cutTest η u k) x v =
      η (k • x) * fderiv ℝ u x v + u x * (k * fderiv ℝ η (k • x) v) := by
  have h : DifferentiableAt ℝ (fun y : Point n => η (k • y)) x :=
    (hη.comp (contDiff_id.const_smul k)).differentiable one_ne_zero x
  unfold cutTest
  rw [fderiv_fun_mul h (hd.differentiable one_ne_zero x), fderiv_comp_smul]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem cut_mass (hη : ContDiff ℝ 1 η) (h01 : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hzero : η 0 = 1) (hd : ContDiff ℝ 1 u) (hi : Integrable u volume) :
    Tendsto (fun k => ∫ x, cutTest η u k x) (𝓝 (0:ℝ)) (𝓝 (∫ x, u x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖)
    (.of_forall fun k => (cut_contDiff hη hd k).continuous.aestronglyMeasurable)
    (.of_forall fun k => .of_forall fun x => ?_) hi.norm (.of_forall fun x => ?_)
  · rw [cutTest, norm_mul, Real.norm_eq_abs (η _), abs_of_nonneg (h01 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 _).2
  · have hc : Continuous (fun k : ℝ => η (k • x) * u x) :=
      (hη.continuous.comp (continuous_id.smul continuous_const)).mul continuous_const
    simpa only [cutTest, zero_smul, hzero, one_mul] using hc.tendsto 0

/-- The derivative of the rescaled cutoff carries a factor k. Degree-one
homogeneity absorbs it into the weight, leaving a bounded function of kx. -/
private theorem cut_weighted_bound (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hη : ContDiff ℝ 1 η) (hs : HasCompactSupport η) (h01 : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hd : ContDiff ℝ 1 u) (hu : ∀ x, 0 ≤ u x) (i : Fin n) (v : Point n) :
    ∃ M : ℝ, ∀ (k : ℝ) (x : Point n),
      ‖weight a p i x * |fderiv ℝ (cutTest η u k) x v|‖ ≤
        weight a p i x * |fderiv ℝ u x v| + M * u x := by
  have hc : Continuous (fun y => fderiv ℝ η y v) :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : HasCompactSupport (fun y => fderiv ℝ η y v) :=
    (hs.fderiv ℝ).comp_left (g := fun A : Point n →L[ℝ] ℝ => A v) rfl
  have hB := ((weight_continuous a hp i).mul hc.abs).bddAbove_range_of_hasCompactSupport
    (hs'.abs.mul_left (f := weight a p i))
  obtain ⟨M, hM⟩ := hB
  refine ⟨M, fun k x => ?_⟩
  have hx := weight_nonneg ha p i x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (abs_nonneg _)),
    cut_fderiv hη hd]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx).trans ?_
  rw [mul_add, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hu x), abs_of_nonneg (h01 _).1]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (abs_nonneg _) (h01 _).2) hx) ?_
  have hM' : weight a p i (k • x) * |fderiv ℝ η (k • x) v| ≤ M :=
    hM (mem_range_self (k • x))
  rw [weight_smul ha hp] at hM'
  linarith only [mul_le_mul_of_nonneg_right hM' (hu x)]

private theorem cut_weighted_tendsto (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hη : ContDiff ℝ 1 η) (hs : HasCompactSupport η) (h01 : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hzero : η 0 = 1) (hd : ContDiff ℝ 1 u) (hu : ∀ x, 0 ≤ u x)
    (hi : Integrable u volume) (i : Fin n) (v : Point n)
    (hw : Integrable (fun x => weight a p i x * |fderiv ℝ u x v|) volume) :
    Tendsto (fun k => ∫ x, weight a p i x * |fderiv ℝ (cutTest η u k) x v|)
      (𝓝 (0:ℝ)) (𝓝 (∫ x, weight a p i x * |fderiv ℝ u x v|)) := by
  obtain ⟨M, hM⟩ := cut_weighted_bound ha hp hη hs h01 hd hu i v
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => weight a p i x * |fderiv ℝ u x v| + M * u x) ?_
    (.of_forall fun k => .of_forall (hM k)) (hw.add (hi.const_mul M)) ?_
  · exact .of_forall fun k => ((weight_continuous a hp i).mul
      (((cut_contDiff hη hd k).continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := v))).abs).aestronglyMeasurable
  · filter_upwards with x
    have hscale : Continuous (fun k : ℝ => k • x) := continuous_id.smul continuous_const
    have hc : Continuous (fun k => weight a p i x * |fderiv ℝ (cutTest η u k) x v|) := by
      simp_rw [cut_fderiv hη hd]
      exact continuous_const.mul (((hη.continuous.comp hscale).mul continuous_const).add
        (continuous_const.mul (continuous_id.mul
          (((hη.continuous_fderiv one_ne_zero).comp hscale).clm_apply continuous_const)))).abs
    have heq : cutTest η u 0 = u := by ext x; simp [cutTest, hzero]
    simpa only [heq] using hc.tendsto 0

/-- Extend the compactly supported smooth inequality without requiring
the function or its unweighted derivative to have a finite first moment. -/
theorem extend_smooth_test (ha : 0 ≤ a) (hp : 1 ≤ p)
    (H : ∀ u : Point n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
      C*(∫ x, u x) ≤ ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)|)
    (u : Point n → ℝ) (hd : ContDiff ℝ 1 u) (hu : ∀ x, 0 ≤ u x) (hi : Integrable u volume)
    (hw : ∀ i, Integrable (fun x => weight a p i x * |fderiv ℝ u x (Pi.single i 1)|) volume) :
    C*(∫ x, u x) ≤ ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)| := by
  obtain ⟨η, hη, hs, h01, hzero⟩ := exists_unit_cutoff n
  have lhs := (cut_mass hη h01 hzero hd hi).const_mul C
  have rhs := tendsto_finsetSum Finset.univ fun i _ =>
    cut_weighted_tendsto ha hp hη hs h01 hzero hd hu hi i (Pi.single i 1) (hw i)
  refine le_of_tendsto_of_tendsto (lhs.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    (rhs.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact H _ (cut_contDiff hη hd k) (cut_support hs u (mem_Ioi.mp hk).ne')
    (fun x => mul_nonneg (h01 (k • x)).1 (hu x))

end Teichmuller
