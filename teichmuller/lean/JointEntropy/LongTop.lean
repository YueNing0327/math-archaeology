import JointEntropy.FaceDefs
import JointEntropy.FaceMarginal
import JointEntropy.LongSide
import JointEntropy.Pole

/-!
# Top row of the long cycle

Pair opposite faces by reflection in the midpoint of the other interval.
The triangle inequality for the diagonal norm removes both translations at
once. The resulting symmetric integral is exactly the pole mean at the
ratio of the two full widths.
-/

noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {p c : ℝ}

private theorem top_continuous (hp : 1 < p) (c t : ℝ) :
    Continuous (pole p c t) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  unfold pole
  exact (continuous_const.add (continuous_const.mul
    (continuous_id'.abs.rpow_const (fun _ => .inr hp0.le)))).rpow_const
      (fun _ => .inr (by positivity))

private theorem top_symmetric (hp : 1 < p) (c d v : ℝ) :
    (∫ r in (-v)..v, pole p c d r) = 2 * (∫ r in (0:ℝ)..v, pole p c d r) := by
  have h := top_continuous hp c d
  have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := v) (pole p c d)
  have hsym (r : ℝ) : pole p c d (-r) = pole p c d r := by simp only [pole, abs_neg]
  simp only [hsym, neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-v) 0) (h.intervalIntegrable 0 v), ← he, two_mul]

private theorem top_scale (hp : 1 < p) (hc : 0 < c) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    pole p c d (d*x) = d * pole p c 1 x := by
  have hp0 := zero_lt_one.trans hp
  have hpos : 0 ≤ 1 + c * |x|^p := by positivity
  unfold pole
  rw [abs_one, Real.one_rpow, abs_mul, abs_of_pos hd,
    Real.mul_rpow hd.le (abs_nonneg _), mul_left_comm c, ← mul_one_add,
    Real.mul_rpow (Real.rpow_nonneg hd.le _) hpos, one_div,
    Real.rpow_rpow_inv hd.le hp0.ne']

private theorem top_center (hp : 1 < p) (hc : 0 < c) {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    (∫ r in a..b, pole p c d (2*r - (b+a))) = (b-a)*d*poleMean p c ((b-a)/d) := by
  rw [intervalIntegral.integral_comp_mul_sub _ (by norm_num : (2:ℝ) ≠ 0),
      show 2*a-(b+a) = -(b-a) by ring, show 2*b-(b+a) = b-a by ring,
      smul_eq_mul, top_symmetric hp]
  have he (t : ℝ) : pole p c d ((b-a)*t) = d * pole p c 1 ((b-a)/d*t) := by
    rw [← top_scale hp hc hd, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (pole p c d) (b-a)
  simp only [smul_eq_mul, mul_zero, mul_one, he, intervalIntegral.integral_const_mul] at hs
  rw [← hs]
  unfold poleMean
  ring

variable {n : ℕ} [NeZero n] {l u : Point n}

private theorem top_distinct (hn : 3 ≤ n) : (0:Fin n) ≠ 1 := by
  intro h
  have e := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at e

theorem long_top_face (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (h : ∀ i, l i < u i) (t : ℝ) :
    faceAvg l u 0 t (weight (longTable n p c) p 0) =
      (∫ r in (l 1)..(u 1), pole p c t r) / (u 1-l 1) := by
  rw [funext (long_weight_zero hn hp hc)]
  exact faceAvg_two h (top_distinct hn) t (pole p c) (top_continuous hp c t)

/-- Opposite points on the two faces, reflected across the center
of the tangential interval. -/
private theorem pole_reflected (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (a b t r : ℝ) :
    pole p c (b-a) (2*r-t) ≤ pole p c a (t-r) + pole p c b r := by
  let x : Point n := fun i => if i = 0 then b else r
  let y : Point n := fun i => if i = 0 then -a else -(t-r)
  have hw := weight_add_le (longTable_nonneg hn hp hc) hp.le 0 x y
  simp only [long_weight_zero hn hp hc, x, y, Pi.add_apply, ite_true,
    ite_eq_right (top_distinct hn).symm] at hw
  rw [show b-a = b + -a by ring, show 2*r-t = r + -(t-r) by ring, add_comm (pole p c a _)]
  simpa only [pole, abs_neg] using hw

theorem long_top_lower (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (h : ∀ i, l i < u i) :
    poleMean p c ((u 1-l 1)/(u 0-l 0)) ≤ rowCharge (longTable n p c) p l u 0 := by
  have hd := sub_pos.mpr (h 0)
  have hv := sub_pos.mpr (h 1)
  have hl : Continuous (fun r => pole p c (l 0) (u 1+l 1-r)) :=
    (top_continuous hp c (l 0)).comp (continuous_const.sub continuous_id')
  have hu := top_continuous hp c (u 0)
  have hm : Continuous (fun r => pole p c (u 0-l 0) (2*r-(u 1+l 1))) :=
    (top_continuous hp c (u 0-l 0)).comp
      ((continuous_const.mul continuous_id').sub continuous_const)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (h 1).le
    (hm.intervalIntegrable _ _) ((hl.fun_add hu).intervalIntegrable _ _)
    (fun r _ => pole_reflected hn hp hc (l 0) (u 0) (u 1+l 1) r)
  rw [top_center hp hc hd, intervalIntegral.integral_add
    (hl.intervalIntegrable _ _) (hu.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_left, add_sub_cancel_right] at hi
  rw [rowCharge, long_top_face hn hp hc h, long_top_face hn hp hc h,
    ← add_div, le_div_iff₀ hd, le_div_iff₀ hv]
  linarith only [hi]

theorem long_top_unit (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c) :
    rowCharge (longTable n p c) p (-1) 1 0 = poleMean p c 1 := by
  have h (i : Fin n) : (-1 : Point n) i < (1 : Point n) i := by
    simp
  have he : pole p c (-1) = pole p c 1 := by ext; simp [pole]
  rw [rowCharge, long_top_face hn hp hc h, long_top_face hn hp hc h]
  simp only [Pi.neg_apply, Pi.one_apply, he, top_symmetric hp, ← scale_poleMean]
  ring

end Teichmuller
