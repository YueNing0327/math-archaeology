import JointEntropy.ConeSlice
import JointEntropy.ConePartition
import JointEntropy.AngularMeasurable
import JointEntropy.AngularBound

/-! From signed smooth face tests to the actual weighted perimeter.
We slice physical cones without changing the coordinates of the competitor.
This avoids a separate covariance result for its BV derivative under scaling.
-/
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} [NeZero n] {a : Table n} {p C : ℝ} {s : Point n}

theorem angular_sum (hp : 1 ≤ p) (hs : ∀ i, 0 < s i) (htest : SmoothFaces a p s C)
    {u : Point n → ℝ} (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) :
    (∫⁻ x, ENNReal.ofReal (C * u x)) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal (angularTerm a p s u i x) := by
  let f (i : Fin n) (x : Point n) := ENNReal.ofReal (angularTerm a p s u i x)
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : Measurable (f i) :=
    (angular_measurable hp s hd i).ennreal_ofReal
  have hm' : Measurable (fun x => ∑ i, f i x) := Finset.measurable_fun_sum _ hm
  change _ ≤ ∑ i, ∫⁻ x, f i x
  rw [← lintegral_finsetSum _ hm, cone_partition hs, cone_partition hs (fun x => ∑ i, f i x)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [cone_slice hs k (f := fun x => ENNReal.ofReal (C * u x))
      ((measurable_const.mul hd.continuous.measurable).ennreal_ofReal),
    cone_slice hs k hm']
  apply lintegral_mono_ae
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with t ht
  refine (htest u hd hc hu k t ht).trans_eq ?_
  apply lintegral_congr_ae
  filter_upwards [faceLaw_on_cone hs k ht] with x hx
  exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.ofReal (cone_term_eq hs hx.1 hx.2 i).symm


theorem smooth_of_faces (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (htest : SmoothFaces a p s C) (u : Point n → ℝ) (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) :
    C * (∫ x, u x) ≤ ∑ i, ∫ x, weight a p i x * |fderiv ℝ u x (Pi.single i 1)| := by
  change _ ≤ ∑ i, ∫ x, variationTerm a p u i x
  have hv (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ ∫ x, variationTerm a p u i x :=
    integral_nonneg (variation_nonneg ha p u i)
  rcases le_total C 0 with hn|hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (integral_nonneg hu)).trans (Finset.sum_nonneg hv)
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hv), ENNReal.ofReal_sum_of_nonneg hv,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hd.continuous.integrable_of_hasCompactSupport hc).const_mul C)
      (.of_forall (fun x => mul_nonneg hC (hu x)))]
  refine (angular_sum hp hs htest hd hc hu).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (angular_variation ha hp hs hd hc hu i).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (variation_integrable hp hd hc i)
      (.of_forall (variation_nonneg ha p u i))).symm

/-- The implication is for every admissible finite perimeter set, including
unbounded sets and sets with infinite weighted perimeter. -/
theorem from_faces (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (htest : SmoothFaces a p s C) (E : Region n) : ENNReal.ofReal C ≤ cost a p E :=
  from_smooth ha hp (smooth_of_faces ha hp hs htest) E

theorem centered_optimal_of_faces (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (htest : SmoothFaces a p s (boxObjective a p s)) (E : Region n) :
    cost a p (boxRegion (-s) s (fun i => neg_lt_self (hs i))) ≤ cost a p E := by
  rw [centered_box_cost ha.nonneg hp hs]
  exact from_faces ha hp hs htest E

theorem boxWins_of_faces (hp : 1 ≤ p)
    (h : ∀ a : Table n, Positive a → ∃ s : Point n, (∀ i, 0 < s i) ∧
      SmoothFaces a p s (boxObjective a p s)) : BoxWins n p := by
  intro a ha
  obtain ⟨s, hs, hf⟩ := h a ha
  have hc (i : Fin n) : (-s) i < s i := neg_lt_self (hs i)
  exact ⟨boxRegion (-s) s hc, boxRegion_isBox hc, centered_optimal_of_faces ha hp hs hf⟩

end Teichmuller

