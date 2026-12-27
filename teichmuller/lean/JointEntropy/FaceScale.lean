import JointEntropy.FlowDefs

/-! Parametrize either signed physical face from the single positive face
of the unit reference box. The tangential Jacobian is strictly positive
and finite, so it can be cancelled in an extended-real inequality. -/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {s : Point n} {a : Table n} {p : ℝ}

private theorem map_symmetric_side {d r : ℝ} (hd : d ≠ 0) (hr : |d| = r) :
    (volume.restrict (Ioo (-1:ℝ) 1)).map (fun x => d*x) =
      ENNReal.ofReal |d⁻¹| • volume.restrict (Ioo (-r) r) := by
  have hp : (fun x => d*x) ⁻¹' Ioo (-r) r = Ioo (-1:ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo, ← abs_lt, abs_mul, ← hr]
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ (abs_pos.mpr hd) (b := |x|) (c := 1))
  have hm : Measurable (fun x => d*x) := by fun_prop
  rw [← hp, ← Measure.restrict_map hm measurableSet_Ioo, Real.map_volume_mul_left hd,
    Measure.restrict_smul]

theorem faceLaw_scale (hs : ∀ i, 0 < s i) (k : Fin n) {t : ℝ} (ht : t ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      (boxFace (-1) 1 k 1).map (fun x j => (t / s k) * s j * x j) = c • faceLaw s k t := by
  let d := fun j => (t / s k) * s j
  let r := faceSize s k t
  have hd (j : Fin n) : d j ≠ 0 := mul_ne_zero (div_ne_zero ht (hs k).ne') (hs j).ne'
  have hk : d k = t := div_mul_cancel₀ t (hs k).ne'
  have hr (j : Fin n) : |d j| = r j := by
    simp only [d, r, faceSize, Pi.smul_apply, smul_eq_mul, abs_mul, abs_div,
      abs_of_pos (hs k), abs_of_pos (hs j)]
  let g (j : Fin n) (x : ℝ) := d j*x
  let w (j : Fin n) := if j = k then (1:ℝ≥0∞) else ENNReal.ofReal |(d j)⁻¹|
  let μ := update (side (-1 : Point n) 1) k (Measure.dirac 1)
  let ν := update (side (-r) r) k (Measure.dirac t)
  have hmap (j : Fin n) : (μ j).map (g j) = w j • ν j := by
    by_cases hj : j = k
    · subst j
      simp [μ, ν, w, g, Measure.map_dirac, hk]
    · simp only [μ, ν, w, update_of_ne hj, ite_eq_right hj]
      exact map_symmetric_side (hd j) (hr j)
  refine ⟨∏ j, w j, Finset.prod_ne_zero_iff.mpr ?_, ENNReal.prod_ne_top ?_, ?_⟩
  · intro j _
    unfold w
    split
    · exact one_ne_zero
    · exact ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (hd j)))
  · intro j _
    unfold w
    split <;> finiteness
  · change (Measure.pi μ).map (fun x j => g j (x j)) = _ • Measure.pi ν
    have hm (j : Fin n) : Measurable (g j) := by unfold g; fun_prop
    rw [Measure.pi_map_pi (μ := μ) (f := g) (fun j => (hm j).aemeasurable)]
    refine Measure.pi_eq fun S _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hmap, smul_apply, smul_eq_mul]

theorem faceTerm_measurable (_ha : Positive a) (hp : 1 ≤ p) {u : Point n → ℝ}
    (hd : ContDiff ℝ 1 u) (s : Point n) (k : Fin n) (t : ℝ) (i : Fin n) :
    Measurable (faceTerm a p s u k t i) := by
  have hw := weight_continuous a hp i
  unfold faceTerm
  by_cases h : i = k
  · simp only [h, ite_true]
    have hr : Measurable (radial a p k) :=
      (measurable_const.mul ((continuous_apply k).abs.measurable.pow_const (p-1))).mul
        ((weight_continuous a hp k).measurable.pow_const (1-p))
    exact hr.mul hd.continuous.measurable
  · simp only [ite_eq_right h]
    have hv : Continuous (fun x => weight a p i x * u x) := hw.mul hd.continuous
    have hb : Continuous (fun x => boundaryPair a p u i x (faceSize s k t i)) :=
      (hv.comp (continuous_id'.update i continuous_const)).add
        (hv.comp (continuous_id'.update i continuous_const))
    have hc : Continuous (direction u i) :=
      (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hw.mul hc.abs).add (hb.div_const _)).measurable

end Teichmuller

