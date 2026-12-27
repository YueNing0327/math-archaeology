import JointEntropy.AngularDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Radial charges in the physical coordinates. Differentiation is with
respect to the nonnegative radius, not the signed coordinate. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ}

/-- Split out the varying term before taking the real root. -/
theorem weight_update_eq (a : Table n) (p : ℝ) (i : Fin n) (x : Point n) (r : ℝ) :
    weight a p i (update x i r) =
      (a i i * |r|^p + ∑ j ∈ Finset.univ.erase i, a i j * |x j|^p)^(1/p) := by
  unfold weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem weight_update_neg (a : Table n) (p : ℝ) (i : Fin n) (x : Point n) (r : ℝ) :
    weight a p i (update x i (-r)) = weight a p i (update x i r) := by
  rw [weight_update_eq, weight_update_eq, abs_neg]

theorem radial_update_neg (a : Table n) (p : ℝ) (i : Fin n) (x : Point n) (r : ℝ) :
    radial a p i (update x i (-r)) = radial a p i (update x i r) := by
  simp only [radial, update_self, abs_neg, weight_update_neg]

theorem radial_deriv (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (x : Point n)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => weight a p i (update x i r)) (radial a p i (update x i t)) t := by
  let C := ∑ j ∈ Finset.univ.erase i, a i j * |x j|^p
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha i j).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hp₀ := zero_lt_one.trans_le hp
  have hsum := add_pos_of_pos_of_nonneg (mul_pos (ha i i) (Real.rpow_pos_of_pos ht p)) hC
  have hid : HasDerivAt (fun r : ℝ => |r|) 1 t := by
    apply (hasDerivAt_id' t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu using abs_of_pos hu
  have hbase : a i i * |t| ^ p + C ≠ 0 := by
    rw [abs_of_pos ht]
    exact hsum.ne'
  have h := (((hid.rpow_const (.inr hp)).const_mul (a i i)).add_const C).rpow_const
    (p := 1/p) (.inl hbase)
  simp_rw [radial, update_self, weight_update_eq, abs_of_pos ht]
  change HasDerivAt (fun r => (a i i * |r|^p + C)^(1/p))
    (a i i * t^(p-1) * ((a i i*t^p+C)^(1/p))^(1-p)) t
  rw [← Real.rpow_mul hsum.le, show 1/p * (1-p) = 1/p - 1 by field_simp]
  rw [abs_of_pos ht] at h
  convert h using 1
  field_simp

/-- The incoming half-line is also parametrized by the outward radius. -/
theorem radial_deriv_neg (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (x : Point n)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => weight a p i (update x i (-r))) (radial a p i (update x i (-t))) t := by
  simp only [weight_update_neg, radial_update_neg]
  exact radial_deriv ha hp i x ht

theorem radial_nonneg (ha : Positive a) (_hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    0 ≤ radial a p i x :=
  mul_nonneg (mul_nonneg (ha i i).le (Real.rpow_nonneg (abs_nonneg _) _))
    (Real.rpow_nonneg (weight_nonneg ha.nonneg p i x) _)

/-- The ratio also has the correct value at the origin: at p=1 the
exponent is zero, whereas for p>1 the radial charge there vanishes. -/
theorem radial_ratio (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    radial a p i x = (a i i)^(1/p) *
      (((a i i)^(1/p) * |x i|) / weight a p i x)^(p-1) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hd := Real.rpow_pos_of_pos (ha i i) (1/p)
  have hw := weight_nonneg ha.nonneg p i x
  have hpow : (a i i)^(1/p) * ((a i i)^(1/p))^(p-1) = a i i := by
    have h := Real.rpow_add hd 1 (p-1)
    rw [show (1:ℝ)+(p-1) = p by ring, Real.rpow_one, one_div,
      Real.rpow_inv_rpow (ha i i).le hp₀.ne'] at h
    simpa only [one_div] using h.symm
  rw [radial, Real.div_rpow (mul_nonneg hd.le (abs_nonneg _)) hw,
    Real.mul_rpow hd.le (abs_nonneg _), show 1-p = -(p-1) by ring,
    Real.rpow_neg hw, div_eq_mul_inv _ ((weight a p i x)^(p-1)), ← mul_assoc, ← mul_assoc, hpow]

theorem radial_le (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    radial a p i x ≤ (a i i)^(1/p) := by
  rw [radial_ratio ha hp]
  have hd := Real.rpow_pos_of_pos (ha i i) (1/p)
  have hw := weight_nonneg ha.nonneg p i x
  refine mul_le_of_le_one_right hd.le
    (Real.rpow_le_one (div_nonneg (mul_nonneg hd.le (abs_nonneg _)) hw) ?_ (sub_nonneg.mpr hp))
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).mpr (weight_coord_le ha.nonneg hp i i x)

theorem radial_measurable (a : Table n) (hp : 1 ≤ p) (i : Fin n) :
    Measurable (radial a p i) := by
  have h : Continuous (fun x : Point n => |x i|) := (continuous_apply i).abs
  exact (measurable_const.mul (h.measurable.pow_const (p-1))).mul
    ((weight_continuous a hp i).measurable.pow_const (1-p))

theorem radial_integrable {μ : Measure (Point n)} [IsFiniteMeasure μ]
    (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) :
    Integrable (radial a p i) μ :=
  (integrable_const ((a i i)^(1/p))).mono_nonneg
    (radial_measurable a hp i).aestronglyMeasurable (.of_forall (radial_nonneg ha hp i))
    (.of_forall (radial_le ha hp i))

theorem radial_mul_integrable {μ : Measure (Point n)} {u : Point n → ℝ}
    (hu : Integrable u μ) (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) :
    Integrable (fun x => radial a p i x * u x) μ := by
  refine (hu.norm.const_mul ((a i i)^(1/p))).mono'
    ((radial_measurable a hp i).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radial_nonneg ha hp i x)]
  exact mul_le_mul_of_nonneg_right (radial_le ha hp i x) (norm_nonneg _)

end Teichmuller

