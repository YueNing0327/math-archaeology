import JointEntropy.FaceDefs
import JointEntropy.FaceMarginal
import JointEntropy.Pole
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The non-pole rows of the long-cycle table depend only on their cyclic
successor. Their cost on an arbitrary translated box is minimized when
the successor interval is centered. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} [NeZero n] {p c : ℝ} {i : Fin n}

private theorem long_one_ne_zero (hn : 3 ≤ n) : (1:Fin n) ≠ 0 := by
  intro h
  have e := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at e

theorem longTable_nonneg (_hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) :
    0 ≤ longTable n p c := by
  have he := edgeRate_pos hp hc
  intro i j
  change 0 ≤ longTable n p c i j
  unfold longTable
  split_ifs <;> positivity

theorem long_weight_zero (hn : 3 ≤ n) (_hp : 1 < p) (_hc : 0 < c) (x : Point n) :
    weight (longTable n p c) p 0 x = pole p c (x 0) (x 1) := by
  have h := long_one_ne_zero hn
  have heq (j : Fin n) :
      longTable n p c 0 j * |x j|^p =
        (if j = 0 then |x j|^p else 0) + (if j = 1 then c * |x j|^p else 0) := by
    by_cases hj : j = 0
    · subst j
      simp [longTable, h.symm]
    · simp [longTable, hj, ite_mul]
  unfold weight pole
  simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem long_weight_ne (_hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (hi : i ≠ 0) (x : Point n) :
    weight (longTable n p c) p i x = 2 * edgeRate p c * |x (i+1)| := by
  have he := edgeRate_pos hp hc
  have hp0 := zero_lt_one.trans hp
  unfold weight
  simp only [longTable, hi, ite_false, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← Real.mul_rpow (by positivity) (abs_nonneg _), one_div,
    Real.rpow_rpow_inv (by positivity) hp0.ne']

/-- Compare with -x to the left of the midpoint and x to the right.
The integrals of the two affine minorants add up to the sharp bound. -/
theorem long_abs_lower {a b : ℝ} (hab : a ≤ b) :
    (b-a)^2 / 4 ≤ ∫ x in a..b, |x| := by
  let m := (a+b)/2
  have ha : a ≤ m := by unfold m; linarith
  have hb : m ≤ b := by unfold m; linarith
  have h₁ : (∫ x in a..m, -x) ≤ ∫ x in a..m, |x| :=
    intervalIntegral.integral_mono_on ha (continuous_id'.neg.intervalIntegrable _ _)
      (continuous_id'.abs.intervalIntegrable _ _) (fun x _ => neg_le_abs x)
  have h₂ : (∫ x in m..b, x) ≤ ∫ x in m..b, |x| :=
    intervalIntegral.integral_mono_on hb (continuous_id'.intervalIntegrable _ _)
      (continuous_id'.abs.intervalIntegrable _ _) (fun x _ => le_abs_self x)
  have h := add_le_add h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals
    (continuous_id'.abs.intervalIntegrable _ _) (continuous_id'.abs.intervalIntegrable _ _),
    intervalIntegral.integral_neg, integral_id, integral_id] at h
  exact le_trans (le_of_eq (by unfold m; ring)) h

theorem long_abs_center {a b : ℝ} (hab : a ≤ b) (he : a = -b) :
    (∫ x in a..b, |x|) = (b-a)^2 / 4 := by
  have ha : a ≤ 0 := by linarith
  have hb : 0 ≤ b := by linarith
  have h₁ : (∫ x in a..(0:ℝ), |x|) = ∫ x in a..(0:ℝ), -x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun _ hx => abs_of_nonpos hx.2
  have h₂ : (∫ x in (0:ℝ)..b, |x|) = ∫ x in (0:ℝ)..b, x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    exact fun _ hx => abs_of_nonneg hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_id'.abs.intervalIntegrable a 0) (continuous_id'.abs.intervalIntegrable 0 b),
    h₁, h₂, intervalIntegral.integral_neg, integral_id, integral_id, he]
  ring

variable {l u : Point n}

theorem long_side (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) (h : ∀ i, l i < u i)
    (hi : i ≠ 0) :
    rowCharge (longTable n p c) p l u i =
      4 * edgeRate p c * (∫ r in (l (i+1))..(u (i+1)), |r|) /
        (u (i+1) - l (i+1)) / (u i - l i) := by
  have hij : i ≠ i+1 := fun e => long_one_ne_zero hn
    (add_left_cancel (show i+1 = i+0 from e.symm.trans (add_zero i).symm))
  have hface (t : ℝ) :
      faceAvg l u i t (weight (longTable n p c) p i) =
        2 * edgeRate p c * (∫ r in (l (i+1))..(u (i+1)), |r|) / (u (i+1) - l (i+1)) := by
    rw [funext (long_weight_ne hn hp hc hi),
      faceAvg_one h hij t (fun r => 2 * edgeRate p c * |r|) (continuous_const.mul continuous_id'.abs),
      intervalIntegral.integral_const_mul]
  rw [rowCharge, hface, hface]
  ring

theorem long_side_lower (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) (h : ∀ i, l i < u i)
    (hi : i ≠ 0) :
    edgeRate p c * ((u (i+1) - l (i+1)) / (u i - l i)) ≤
      rowCharge (longTable n p c) p l u i := by
  have hw := sub_pos.mpr (h (i+1))
  have hd := sub_pos.mpr (h i)
  have he := edgeRate_pos hp hc
  rw [long_side hn hp hc h hi, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [le_div_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_left (long_abs_lower (h (i+1)).le) he.le]

theorem long_side_center (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) (h : ∀ i, l i < u i)
    (hi : i ≠ 0) (hcen : l (i+1) = -u (i+1)) :
    rowCharge (longTable n p c) p l u i =
      edgeRate p c * ((u (i+1) - l (i+1)) / (u i - l i)) := by
  have hw := sub_pos.mpr (h (i+1))
  rw [long_side hn hp hc h hi, long_abs_center (h (i+1)).le hcen,
    ← mul_div_assoc (edgeRate p c)]
  apply congrArg (fun x : ℝ => x / (u i - l i))
  field_simp

end Teichmuller

