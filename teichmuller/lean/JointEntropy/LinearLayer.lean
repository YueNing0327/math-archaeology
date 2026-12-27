import JointEntropy.LinearDefs
import JointEntropy.Width

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ} {u : Point n → ℝ} {a : Table n} {C t : ℝ}

/-- Inside the layer the positive lengths form the sides of a local box.
The row and column indices here are the actual indices of the weight table,
not a minimizer reordered or selected independently for each row. -/
theorem linear_charge_le (ha : 0 ≤ a)
    (hmin : ∀ s : Point n, (∀ i, 0 < s i) → C ≤ linearBox a s)
    {x : Point n} (hx : t < u x) (hw : ∀ i, 0 < widthAt u i t x) :
    ENNReal.ofReal C ≤ ∑ i, ∑ j, ENNReal.ofReal (a i j) * chargeAt u i j t x := by
  let s : Point n := fun i => widthAt u i t x
  have hnonneg (i j : Fin n) : 0 ≤ a i j * (if i = j then 1 else s j / (2*s i)) := by
    apply mul_nonneg (ha i j)
    split
    · exact zero_le_one
    · exact div_nonneg (hw j).le (mul_pos two_pos (hw i)).le
  refine (ENNReal.ofReal_le_ofReal (hmin s hw)).trans_eq ?_
  unfold linearBox
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (ha i j), chargeAt, ite_eq_left hx]

/-- Integrate the pointwise comparison at one strictly positive level. -/
theorem linear_layer (ha : 0 ≤ a) (hd : Continuous u) (hc : HasCompactSupport u)
    (hmin : ∀ s : Point n, (∀ i, 0 < s i) → C ≤ linearBox a s) (ht : 0 < t) :
    ENNReal.ofReal C * volume {x | t < u x} ≤
      ∑ i, ∑ j, ENNReal.ofReal (a i j) * (∫⁻ x, chargeAt u i j t x) := by
  let S := {x | t < u x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hd.measurable
  let g := fun (i j : Fin n) (x : Point n) => ENNReal.ofReal (a i j) * chargeAt u i j t x
  have hg (i j : Fin n) : Measurable (g i j) :=
    (chargeAt_measurable hd i j t).const_mul _
  have hsum (i : Fin n) : Measurable (fun x => ∑ j, g i j x) :=
    Finset.measurable_fun_sum _ fun j _ => hg i j
  calc
    _ = ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal C) x := by
      rw [lintegral_indicator hS, setLIntegral_const]
    _ ≤ ∫⁻ x, ∑ i, ∑ j, g i j x := by
      refine lintegral_mono (indicator_le fun x hx => ?_)
      exact linear_charge_le ha hmin (show t < u x from hx)
        (fun i => widthAt_pos hd hc i ht hx)
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => hsum i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum _ (fun j _ => hg i j)]
      exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (chargeAt_measurable hd i j t)

end Teichmuller
