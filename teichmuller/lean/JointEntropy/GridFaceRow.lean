import JointEntropy.GridLoss
import JointEntropy.GridFaceAvg

/-! The positive orthant model of each physical row on the signed face.
The diagonal coefficient contributes its p-th root to both averages. -/

noncomputable section
open MeasureTheory Teichmuller
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {a : Table (d+1)}

/-- Quotients of the off-diagonal entries by the diagonal entry. -/
def relative (a : Table (d+1)) (k : Fin (d+1)) : Pt d :=
  fun j => a k (k.succAbove j) / a k k

theorem relative_nonneg (ha : Positive a) (k : Fin (d+1)) : 0 ≤ relative a k :=
  fun j => div_nonneg (ha k (k.succAbove j)).le (ha k k).le

private theorem weighted_sum_eq (ha : Positive a) (p : ℝ) (k : Fin (d+1))
    {x : Pt (d+1)} (hx : x k = 1) :
    ∑ i, a k i * |x i|^p = a k k *
      (1+powerSum p (relative a k) (fun j => |x (k.succAbove j)|)) := by
  rw [Fin.sum_univ_succAbove _ k, hx, abs_one, Real.one_rpow, mul_one, mul_add,
    mul_one, powerSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_abs, relative, ← mul_assoc, mul_div_cancel₀ _ (ha k k).ne']

/-- Pointwise relation on the physical face, including zero tangential
coordinates and without any restriction on the tangential magnitudes. -/
theorem radial_eq (ha : Positive a) (hp : 1 < p) (k : Fin (d+1))
    {x : Pt (d+1)} (hx : x k = 1) :
    radial a p k x = (a k k)^(1/p) *
      disc p (powerSum p (relative a k) (fun j => |x (k.succAbove j)|)) := by
  have hp0 := zero_lt_one.trans hp
  have hk := ha k k
  have hs := add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p (relative_nonneg ha k)
    (fun j => |x (k.succAbove j)|))
  have hexp : 1/p * (1-p) = -gamma p := by
    rw [gamma, mul_sub, mul_one, one_div_mul_cancel hp0.ne']
    ring
  rw [radial, hx, abs_one, Real.one_rpow, mul_one, weight, weighted_sum_eq ha _ _ hx,
    ← Real.rpow_mul (mul_pos hk hs).le, hexp, Real.mul_rpow hk.le hs.le, ← mul_assoc]
  have hdiag : a k k * (a k k)^(-gamma p) = (a k k)^(1/p) := by
    rw [show -gamma p = 1/p - 1 by unfold gamma; ring, Real.rpow_sub_one hk.ne',
      mul_div_cancel₀ _ hk.ne']
  rw [hdiag]
  rfl

theorem edgeValue_eq (ha : Positive a) (hp : 1 < p) (k : Fin (d+1)) (j : Fin d)
    {x : Pt (d+1)} (hx : x k = 1) :
    edgeValue a p k (k.succAbove j) x = (a k k)^(1/p) *
      qPart p (relative a k) (fun i => |x (k.succAbove i)|) j := by
  have heq : edgeValue a p k (k.succAbove j) x =
      relative a k j * |x (k.succAbove j)|^p * radial a p k x := by
    rw [edgeValue, relative, radial, hx, abs_one, Real.one_rpow, mul_one]
    have hd := ha k k
    field_simp
  rw [heq, radial_eq ha hp k hx, qPart, abs_abs]
  ring

private theorem disc_measurable (p : ℝ) (c : Pt d) :
    Measurable (fun x => disc p (powerSum p c x)) := by
  have h : Measurable (powerSum p c) := by
    unfold powerSum
    exact Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul ((continuous_apply j).abs.measurable.pow_const p)
  exact (measurable_const.add h).pow_const _

private theorem qPart_measurable (p : ℝ) (c : Pt d) (j : Fin d) :
    Measurable (fun x => qPart p c x j) :=
  (measurable_const.mul ((continuous_apply j).abs.measurable.pow_const p)).mul
    (disc_measurable p c)

private theorem face_scale (k : Fin (d+1)) {f g : Point (d+1) → ℝ} {C : ℝ}
    (h : ∀ x, x k = 1 → g x = C * f x) :
    faceAvg (-1) 1 k 1 g = C * faceAvg (-1) 1 k 1 f := by
  have he : g =ᵐ[boxFace (-1) 1 k 1] (fun x => C * f x) :=
    (boxFace_ae_eq (-1) 1 k 1).mono fun x hx => h x hx
  rw [faceAvg, faceAvg, integral_congr_ae he, integral_const_mul, mul_div_assoc]

/-- The diagonal edge is the mean radial price on the fixed face. -/
theorem edgeMean_eq (ha : Positive a) (hp : 1 < p) (k : Fin (d+1)) :
    edgeMean a p k k = (a k k)^(1/p) * gMean p (relative a k) := by
  rw [gMean, ← face_avg k (disc_measurable p (relative a k))]
  refine face_scale k fun x hx => ?_
  have h := radial_eq ha hp k hx
  rw [radial, hx, abs_one, Real.one_rpow] at h
  rw [edgeValue, hx, abs_one, Real.one_rpow]
  exact h

/-- For off-diagonal edges the transverse index is represented by succAbove.
No additional factor of two remains after averaging the signed face. -/
theorem marginal_eq (ha : Positive a) (hp : 1 < p) (k : Fin (d+1)) (j : Fin d) :
    marginal a p k (k.succAbove j) = (a k k)^(1/p) * qMean p (relative a k) j := by
  rw [marginal, ite_eq_right (k.succAbove_ne j), qMean,
    ← face_avg k (qPart_measurable p (relative a k) j)]
  exact face_scale k fun _ hx => edgeValue_eq ha hp k j hx

end JointEntropy.Grid
