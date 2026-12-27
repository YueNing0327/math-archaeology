import JointEntropy.LinearDefs
import JointEntropy.BestBox
import JointEntropy.FaceMarginal

/-! At exponent one the normalized face averages are linear combinations
of coordinate means. The diagonal coordinate is fixed at one, while each
free coordinate contributes exactly one half. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {a : Table n} {s : Point n}

theorem faceAvg_abs_one (i j : Fin n) :
    faceAvg (-1) 1 i 1 (fun x : Point n => |x j|) = if i = j then 1 else 1/2 := by
  have hc (k : Fin n) : (-1 : Point n) k < (1 : Point n) k := by norm_num
  by_cases hij : i = j
  · subst j
    have he : (∫ x, |x i| ∂boxFace (-1 : Point n) 1 i 1) =
        (boxFace (-1 : Point n) 1 i 1).real univ := by
      calc
        _ = ∫ _x, (1:ℝ) ∂boxFace (-1 : Point n) 1 i 1 := by
          apply integral_congr_ae
          filter_upwards [boxFace_ae_eq (-1) 1 i 1] with x hx
          simp [hx]
        _ = _ := by simp
    rw [faceAvg, he, div_self (boxFace_real_pos hc i 1).ne', ite_eq_left rfl]
  rw [ite_eq_right hij, faceAvg_one hc hij 1 (fun t => |t|) continuous_id'.abs,
    long_abs_center (hc j).le (by simp)]
  norm_num

/-- Exact evaluation on the unit reference faces. -/
theorem boxObjective_one (_ha : 0 ≤ a) (hs : ∀ i, 0 < s i) :
    boxObjective a 1 s = linearBox a s := by
  unfold boxObjective linearBox
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (1:ℝ) ∈ Icc ((-1 : Point n) i) ((1 : Point n) i) := by norm_num
  have hi (j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun x : Point n => (a i j * s j) * |x j|) (boxFace (-1) 1 i 1) :=
    boxFace_continuous_integrable (by fun_prop) i hm
  have hweight (x : Point n) :
      weight a 1 i (fun j => s j*x j) = ∑ j, (a i j * s j) * |x j| := by
    simp only [weight, div_one, Real.rpow_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_pos (hs j), mul_assoc]
  unfold faceAvg
  simp_rw [hweight]
  rw [integral_finsetSum _ hi, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_div_assoc]
  change a i j * s j * faceAvg (-1) 1 i 1 (fun x : Point n => |x j|) / s i = _
  rw [faceAvg_abs_one]
  by_cases h : i = j
  · subst j
    simp [mul_div_cancel_right₀ _ (hs i).ne']
  rw [ite_eq_right h, ite_eq_right h]
  ring

theorem linearBox_nonneg (ha : 0 ≤ a) (hs : ∀ i, 0 < s i) : 0 ≤ linearBox a s := by
  unfold linearBox
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha i j) ?_
  split
  · exact zero_le_one
  · exact div_nonneg (hs j).le (mul_nonneg (by norm_num) (hs i).le)

theorem rowCharge_sum_one (ha : 0 ≤ a) (hs : ∀ i, 0 < s i) :
    (∑ i, rowCharge a 1 (-s) s i) = linearBox a s :=
  (boxObjective_centered ha le_rfl hs).symm.trans (boxObjective_one ha hs)

theorem box_cost_one (ha : 0 ≤ a) (hs : ∀ i, 0 < s i) (hc : ∀ i, (-s) i < s i) :
    cost a 1 (boxRegion (-s) s hc) = ENNReal.ofReal (linearBox a s) := by
  rw [box_cost ha le_rfl, rowCharge_sum_one ha hs]

variable [NeZero n]

theorem linearBox_min (ha : Positive a) :
    ∃ s : Point n, (∀ i, 0 < s i) ∧
      ∀ t : Point n, (∀ i, 0 < t i) → linearBox a s ≤ linearBox a t := by
  obtain ⟨s, hs, _, hmin⟩ := boxObjective_min ha (p := 1) le_rfl
  refine ⟨s, hs, fun t ht => ?_⟩
  rw [← boxObjective_one ha.nonneg hs, ← boxObjective_one ha.nonneg ht]
  exact hmin t ht

/-- One numerical lower bound for every positive width vector, with an actual
box witnessing equality in both the face and the perimeter formulas. -/
theorem linearBox_attained (ha : Positive a) :
    ∃ C : ℝ, 0 < C ∧ (∀ t : Point n, (∀ i, 0 < t i) → C ≤ linearBox a t) ∧
      ∃ s : Point n, (∀ i, 0 < s i) ∧ s 0 = 1 ∧
        C = ∑ i, rowCharge a 1 (-s) s i ∧
        ∃ B : Region n, IsBox B ∧ B.carrier = boxSet (-s) s ∧ cost a 1 B = ENNReal.ofReal C := by
  obtain ⟨s, hs, hs0, hmin⟩ := boxObjective_min ha (p := 1) le_rfl
  have hc (i : Fin n) : (-s) i < s i := neg_lt_self (hs i)
  refine ⟨boxObjective a 1 s, ?_, fun t ht => ?_, s, hs, hs0,
    boxObjective_centered ha.nonneg le_rfl hs, boxRegion (-s) s hc,
    boxRegion_isBox hc, rfl, centered_box_cost ha.nonneg le_rfl hs hc⟩
  · refine lt_of_lt_of_le ?_ (boxObjective_ratio ha.nonneg (p := 1) le_rfl hs 0 0)
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (ha 0 0) _) (hs 0))
      (mul_pos (by norm_num) (hs 0))
  · exact (hmin t ht).trans_eq (boxObjective_one ha.nonneg ht)

end Teichmuller

