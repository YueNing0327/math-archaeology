import JointEntropy.FlowDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Pointwise logarithmic row deformation. Only the distinguished
coordinate is required to be nonzero; the remaining coordinates can vanish
even at p = 1. -/
noncomputable section
open Set Function
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ}

/-- The unchanged table at the base point of the deformation. -/
theorem logRow_zero (a : Table n) (p : ℝ) (i : Fin n) (d x : Point n) :
    logRow a p i d x 0 = weight a p i x := by
  simp [logRow]

private theorem deformed_component_deriv (c b x p : ℝ) :
    HasDerivAt (fun t => c * |Real.exp (t*b)*x|^p) (c * |x|^p * b * p) 0 := by
  have he (t : ℝ) : c * |Real.exp (t*b)*x|^p =
      c * |x|^p * Real.exp (t * (b*p)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul,
      mul_assoc t]
    ring
  simp_rw [he]
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (b*p)).exp).const_mul (c*|x|^p))
  simpa only [zero_mul, Real.exp_zero, one_mul, mul_assoc] using h

/-- Pull the powers of the fixed coordinates outside the exponential first;
there is no differentiation of the absolute value at a zero coordinate. -/
theorem logRow_deriv (ha : Positive a) (hp : 1 ≤ p) (i : Fin n)
    (d x : Point n) (hx : x i = 1) :
    HasDerivAt (logRow a p i d x) (logSlope a p i d x) 0 := by
  let S := ∑ j, a i j * |x j|^p
  have hs : 0 < S := by
    have hnonneg (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ a i j * |x j|^p :=
      mul_nonneg (ha i j).le (Real.rpow_nonneg (abs_nonneg _) _)
    exact lt_of_lt_of_le (by simpa [hx] using ha i i)
      (Finset.single_le_sum hnonneg (Finset.mem_univ i))
  let F := fun j (t : ℝ) => a i j * |Real.exp (t * (d j - d i)) * x j|^p
  let G := fun j => a i j * |x j|^p * (d j - d i) * p
  have hd : HasDerivAt (fun t => ∑ j, F j t) (∑ j, G j) 0 :=
    HasDerivAt.fun_sum (fun j _ => deformed_component_deriv _ _ _ _)
  have h₀ : (∑ j, F j 0) = S := by simp [F, S]
  have h := hd.rpow_const (p := 1/p) (.inl (h₀.trans_ne hs.ne'))
  rw [h₀] at h
  have hp₀ := zero_lt_one.trans_le hp
  have heq : (∑ j, G j) * (1/p) * S^(1/p - 1) = logSlope a p i d x := by
    have hpow : (weight a p i x)^(1-p) = S^(1/p - 1) := by
      change (S^(1/p))^(1-p) = _
      rw [← Real.rpow_mul hs.le, show 1/p * (1-p) = 1/p-1 by field_simp]
    unfold logSlope edgeValue
    simp_rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold G
    field_simp
  rw [heq] at h
  exact h

/-- A convex combination of the two deformed values dominates the
intermediate one coordinatewise in absolute value, since the sign of each
fixed coordinate is the same along the whole path. -/
theorem logRow_convex (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d x : Point n) :
    ConvexOn ℝ univ (logRow a p i d x) := by
  refine ⟨convex_univ, ?_⟩
  intro t _ u _ r s hr hs hrs
  let v := fun t : ℝ => fun j => Real.exp (t * (d j-d i)) * x j
  have h := (weight_convex ha.nonneg hp i).2 (mem_univ (v t)) (mem_univ (v u)) hr hs hrs
  refine le_trans (weight_abs_mono ha.nonneg hp i (x := v (r • t+s • u)) ?_) h
  intro j
  let b := d j-d i
  have he := convexOn_exp.2 (mem_univ (t*b)) (mem_univ (u*b)) hr hs hrs
  simp only [smul_eq_mul] at he
  have he' : Real.exp ((r*t+s*u)*b) ≤ r*Real.exp (t*b) + s*Real.exp (u*b) := by
    rw [add_mul, mul_assoc, mul_assoc s]
    exact he
  change |Real.exp ((r*t+s*u)*b) * x j| ≤
    |r*(Real.exp (t*b) * x j) + s*(Real.exp (u*b) * x j)|
  have hpos : 0 ≤ r*Real.exp (t*b) + s*Real.exp (u*b) := by positivity
  rw [← mul_assoc r, ← mul_assoc s, ← add_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right he' (abs_nonneg _)

/-- The row's supporting line is valid globally, in both directions. -/
theorem logRow_support (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d x : Point n)
    (hx : x i = 1) (t : ℝ) :
    logRow a p i d x 0 + logSlope a p i d x * t ≤ logRow a p i d x t := by
  have h := logRow_convex ha hp i d x
  have hd := logRow_deriv ha hp i d x hx
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hle := h.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) ht hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr ht)] at hle
    linarith only [hle]
  · simp [ht]
  · have hle := h.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) ht hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht)] at hle
    linarith only [hle]

end Teichmuller

