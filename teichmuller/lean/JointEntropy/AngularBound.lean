import JointEntropy.AngularDefs
import JointEntropy.AngularMeasurable
import JointEntropy.Radial
import JointEntropy.RayFTC
import JointEntropy.RayMerge
import JointEntropy.BoxFTC
import JointEntropy.LinearProject

/-! Physical-coordinate comparison on each i-line. The exterior pays
both radial terms and both traces of the test function. The interior
receives the two trace charges uniformly, exactly once. -/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ} {s : Point n} {u : Point n → ℝ}

private theorem axis_compact {f : Point n → ℝ} (hf : HasCompactSupport f)
    (i : Fin n) (x : Point n) : HasCompactSupport (fun t => f (update x i t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport f) from hf).image (continuous_apply i)) ?_
  exact fun t ht => ⟨update x i t, subset_tsupport f ht, update_self ..⟩

private theorem axis_derivative (hd : ContDiff ℝ 1 u) (i : Fin n) (x : Point n) (t : ℝ) :
    HasDerivAt (fun r => u (update x i r)) (direction u i (update x i t)) t := by
  have hline : HasDerivAt (fun r => update x i r) (Pi.single i 1) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases h : j = i
    · subst j
      simpa only [update_self, Pi.single_eq_same] using hasDerivAt_id' t
    · simpa only [update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const t (x j)
  exact ((hd.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _ hline

private theorem axis_derivative_neg (hd : ContDiff ℝ 1 u) (i : Fin n) (x : Point n) (t : ℝ) :
    HasDerivAt (fun r => u (update x i (-r))) (-direction u i (update x i (-t))) t := by
  have hneg : HasDerivAt (fun z : ℝ => -z) (-1) t := (hasDerivAt_id' t).neg
  simpa only [mul_neg, mul_one, comp_def] using
    (axis_derivative hd i x (-t)).comp t hneg

private theorem line_data (ha : Positive a) (hp : 1 ≤ p) (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i : Fin n) (x : Point n) :
    Integrable (fun t => radial a p i (update x i t) * u (update x i t)) volume ∧
    Integrable (fun t => variationTerm a p u i (update x i t)) volume := by
  have hx : Continuous (fun t : ℝ => update x i t) := continuous_const.update i continuous_id'
  have hi := (hd.continuous.comp hx).integrable_of_hasCompactSupport
    (μ := volume) (axis_compact hc i x)
  have hdir : HasCompactSupport (direction u i) := hc.fderiv_apply ℝ (Pi.single i 1)
  constructor
  · refine hi.bdd_mul (c := (a i i)^(1/p))
      ((radial_measurable a hp i).comp hx.measurable).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg ha hp i _)]
    exact radial_le ha hp i _
  · exact ((variation_continuous hp hd i).comp hx).integrable_of_hasCompactSupport
      ((axis_compact hdir i x).abs.mul_left (f := weight a p i ∘ fun t => update x i t))

/-- Compare on each coordinate line; the same radius is used in both
orientations, with the reversed test derivative on the negative ray. -/
theorem angular_line (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x)
    (i : Fin n) (x : Point n) :
    (∫⁻ t : ℝ, ENNReal.ofReal (angularTerm a p s u i (update x i t))) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (variationTerm a p u i (update x i t)) := by
  let X (t : ℝ) := update x i t
  let r := radius s i x
  let W (t : ℝ) := weight a p i (X t)
  let v (t : ℝ) := u (X t)
  let D (t : ℝ) := radial a p i (X t)
  let U (t : ℝ) := direction u i (X t)
  have hX : Continuous X := continuous_const.update i continuous_id'
  have hv : Continuous v := hd.continuous.comp hX
  have hw : Continuous W := (weight_continuous a hp i).comp hX
  have hW (t : ℝ) : 0 ≤ W t := weight_nonneg ha.nonneg p i _
  have hv₀ (t : ℝ) : 0 ≤ v t := hu _
  have hD (t : ℝ) : 0 ≤ D t := radial_nonneg ha hp i _
  have hr : 0 ≤ r := radius_nonneg hs i x
  obtain ⟨hA, hV⟩ := line_data ha hp hd hc i x
  change Integrable (fun t => D t * v t) volume at hA
  change Integrable (fun t => W t * |U t|) volume at hV
  have hpos := ray_ftc (D := D) (U := U) hr hw hv (axis_compact hc i x) hW
    (fun _ ht => radial_deriv ha hp i x ht) (axis_derivative hd i x) hA hV
  have hneg := ray_ftc (D := fun t => D (-t)) (U := fun t => -U (-t)) hr
    (hw.comp continuous_neg) (hv.comp continuous_neg)
    ((axis_compact hc i x).comp_homeomorph (Homeomorph.neg ℝ)) (fun t => hW (-t))
    (fun _ ht => radial_deriv_neg ha hp i x ht) (axis_derivative_neg hd i x) hA.comp_neg
    (by simp only [abs_neg]; exact hV.comp_neg)
  simp only [comp_apply, abs_neg] at hneg
  simp only [angularTerm, update_self, radius_update, boundaryPair, update_idem]
  exact ray_merge hr (mul_nonneg (hW (-r)) (hv₀ (-r))) (mul_nonneg (hW r) (hv₀ r))
    (fun t => mul_nonneg (hD t) (hv₀ t)) (fun t => mul_nonneg (hW t) (abs_nonneg (U t)))
    hA hV hpos hneg

/-- Fubini transfers the two-ray bound to the whole ambient space.
This also includes dimension one: its radius is zero. -/
theorem angular_variation (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) (i : Fin n) :
    (∫⁻ x, ENNReal.ofReal (angularTerm a p s u i x)) ≤
      ∫⁻ x, ENNReal.ofReal (variationTerm a p u i x) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [(split_nonneg_axis i (angular_measurable (a := a) hp s hd i).ennreal_ofReal).2,
      (split_nonneg_axis i (variation_measurable (a := a) hp hd i).ennreal_ofReal).2]
    refine lintegral_mono fun y => ?_
    simpa only [Fin.update_insertNth] using
      angular_line ha hp hs hd hc hu i (i.insertNth (0:ℝ) y)

end Teichmuller

