import JointEntropy.AngularDefs

/-! Measurability of the angular change of variables. The cone radius omits
the active coordinate, so both end walls on a given line use one radius.
No division by a radius is used in proving integrability of the variation. -/
noncomputable section
open MeasureTheory Function
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ} {s : Point n} {u : Point n → ℝ}

theorem direction_continuous (hd : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (direction u i) :=
  (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem variation_continuous (hp : 1 ≤ p) (hd : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (variationTerm a p u i) :=
  (weight_continuous a hp i).mul (direction_continuous hd i).abs

theorem variation_measurable (hp : 1 ≤ p) (hd : ContDiff ℝ 1 u) (i : Fin n) :
    Measurable (variationTerm a p u i) :=
  (variation_continuous hp hd i).measurable

theorem variation_integrable (hp : 1 ≤ p) (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i : Fin n) : Integrable (variationTerm a p u i) volume := by
  have hs : HasCompactSupport (direction u i) :=
    (hc.fderiv ℝ).comp_left (g := fun f : Point n →L[ℝ] ℝ => f (Pi.single i 1)) rfl
  exact (variation_continuous hp hd i).integrable_of_hasCompactSupport
    (hs.abs.mul_left (f := weight a p i))

theorem variation_nonneg (ha : Positive a) (p : ℝ) (u : Point n → ℝ) (i : Fin n) (x : Point n) :
    0 ≤ variationTerm a p u i x :=
  mul_nonneg (weight_nonneg ha.nonneg p i x) (abs_nonneg _)

theorem radius_update (s : Point n) (i : Fin n) (x : Point n) (t : ℝ) :
    radius s i (update x i t) = radius s i x := by
  unfold radius
  congr 1
  apply Finset.sup'_congr _ rfl
  intro j _
  by_cases hj : j = i
  · simp only [hj, ite_true]
  · simp only [ite_eq_right hj, scaleAt, update_of_ne hj]

theorem radius_nonneg (hs : ∀ j, 0 < s j) (i : Fin n) (x : Point n) :
    0 ≤ radius s i x := by
  unfold radius
  apply mul_nonneg (hs i).le
  exact Finset.le_sup'_of_le _ (Finset.mem_univ i) (by simp)

theorem radius_continuous (s : Point n) (i : Fin n) : Continuous (radius s i) := by
  unfold radius
  refine continuous_const.mul (Continuous.finset_sup'_apply (f := fun j x =>
    if j = i then (0:ℝ) else scaleAt s j x) ⟨i, Finset.mem_univ i⟩ ?_)
  intro j _
  by_cases hj : j = i
  · simp only [hj, ite_true]
    exact continuous_const
  · simp only [ite_eq_right hj, scaleAt]
    exact (show Continuous (fun x : Point n => x j) from continuous_apply j).abs.div_const (s j)

theorem angular_measurable (hp : 1 ≤ p) (s : Point n) (hd : ContDiff ℝ 1 u) (i : Fin n) :
    Measurable (angularTerm a p s u i) := by
  have hr := radius_continuous s i
  have hw := weight_continuous a hp i
  have hb : Continuous (fun x => boundaryPair a p u i x (radius s i x)) := by
    have hv : Continuous (fun x => weight a p i x * u x) := hw.mul hd.continuous
    exact (hv.comp (continuous_id'.update i hr.neg)).add (hv.comp (continuous_id'.update i hr))
  have hrp : Measurable (radial a p i) :=
    (measurable_const.mul ((continuous_apply i).abs.measurable.pow_const (p-1))).mul
      (hw.measurable.pow_const (1-p))
  exact Measurable.ite (isOpen_lt (continuous_apply i).abs hr).measurableSet
    ((variation_measurable hp hd i).add (hb.measurable.div (measurable_const.mul hr.measurable)))
    (hrp.mul hd.continuous.measurable)

end Teichmuller

