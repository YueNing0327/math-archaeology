import JointEntropy.KernelTax
import JointEntropy.KernelCosts
import Mathlib.Analysis.Convex.Jensen

/-! Jensen on the coordinate shares of a fixed point of the physical
unit cube. The total power may vanish, and the scales l k / t need not
be at most one. -/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid

variable {d : ℕ} {p t : ℝ} {c : Pt d}

theorem layerLoss_continuous (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) :
    Continuous (layerLoss p c t) := by
  have hsum : Continuous (powerSum p c) := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact (continuous_apply k).abs.rpow_const (fun _ => Or.inr (zero_le_one.trans hp.le))
  unfold layerLoss shade disc
  refine continuous_const.sub ((continuous_const.add (hsum.mul continuous_const)).rpow_const ?_)
  intro x
  exact Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (powerSum_nonneg p hc x) (Real.rpow_nonneg (by positivity) p))).ne'

private theorem argument_mean (ht : 0 < t) {l : Pt d} (hl : 0 ≤ l) (u : Pt d)
    (hz : powerSum p c u ≠ 0) :
    (∑ k, coeff p c u k * (powerSum p c u * (l k / t)^p)) =
      powerSum p c (fun j => u j * l j) * (1/t)^p := by
  conv_rhs => unfold powerSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff, ← mul_assoc, div_mul_cancel₀ _ hz, abs_mul,
    abs_of_nonneg (show 0 ≤ l k from hl k), Real.mul_rpow (abs_nonneg _) (hl k),
    show l k / t = l k * (1/t) by ring,
    Real.mul_rpow (hl k) (by positivity : 0 ≤ 1/t)]
  ring

/-- Pointwise comparison before averaging over the unit cube. -/
theorem scale_jensen_point (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t)
    {l : Pt d} (hl : 0 ≤ l) (u : Pt d) :
    (∑ k, coeff p c u k * shade p (powerSum p c u) (l k / t)) ≤
      layerLoss p c t (fun j => u j * l j) := by
  have hz := powerSum_nonneg p hc u
  rcases hz.eq_or_lt with h | h
  · simp only [coeff, ← h, div_zero, zero_mul, Finset.sum_const_zero]
    have hs := mul_nonneg (powerSum_nonneg p hc (fun j => u j * l j))
      (Real.rpow_nonneg (by positivity : 0 ≤ 1/t) p)
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right hs) (neg_nonpos.mpr (gamma_pos hp).le))
  have hw (k : Fin d) (_ : k ∈ Finset.univ) : 0 ≤ coeff p c u k :=
    div_nonneg (mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) p)) hz
  have hsum : ∑ k, coeff p c u k = 1 := by
    simp only [coeff, ← Finset.sum_div]
    exact div_self h.ne'
  have hm (k : Fin d) (_ : k ∈ Finset.univ) :
      powerSum p c u * (l k / t)^p ∈ Ici (0:ℝ) :=
    mul_nonneg hz (Real.rpow_nonneg (div_nonneg (hl k) ht.le) p)
  have hj := (disc_convex hp).map_sum_le hw hsum hm
  simp only [smul_eq_mul, argument_mean ht hl u h.ne'] at hj
  simp only [layerLoss, shade, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  exact sub_le_sub_left hj _

/-- The integral form on the physical unit cube. Each coordinate is taxed
at its own nonnegative physical ratio, with the same point u as in the
pointwise Jensen comparison. -/
theorem scale_jensen (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) {l : Pt d} (hl : 0 ≤ l) :
    (∑ k, tax p c k (l k / t)) ≤
      ∫ u in unit d, layerLoss p c t (fun j => u j * l j) := by
  have hi (k : Fin d) (_ : k ∈ Finset.univ) :
      Integrable (fun u => coeff p c u k * shade p (powerSum p c u) (l k / t))
        (volume.restrict (unit d)) :=
    tax_integrable hp hc k (div_nonneg (hl k) ht.le)
  have hscale : Continuous (fun u : Pt d => fun j => u j * l j) :=
    continuous_pi fun j => (continuous_apply j).mul continuous_const
  have hj := unit_integrable ((layerLoss_continuous hp hc ht).comp hscale)
  unfold tax
  rw [← integral_finsetSum _ hi]
  exact integral_mono (integrable_finsetSum _ hi) hj (scale_jensen_point hp hc ht hl)

end JointEntropy.Grid
end
