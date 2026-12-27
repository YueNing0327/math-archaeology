import JointEntropy.ThreeFlatDefs
import JointEntropy.MergePower
import JointEntropy.MergeMeanBase
import JointEntropy.CutPull

/-! At each transverse cell use the same coordinates for the height t
and the unit-height comparison. Only after mixing do we sum over the base. -/
open MeasureTheory Set Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Three

variable {m : ℕ} {p : ℝ}

private theorem avg_mix (x : Cell 1 m) {f g w : Pt 1 → ℝ} {R θ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (hle : ∀ y, R * ((1-θ) * f y + θ * g y) ≤ w y) :
    R * ((1-θ) * avg x f + θ * avg x g) ≤ avg x w := by
  have hi {q : Pt 1 → ℝ} (hq : Continuous q) :
      Integrable (fun u => q (point x u)) (volume.restrict (unit 1)) :=
    unit_integrable (hq.comp (show Continuous (point x) by unfold point; fun_prop))
  have hl := (hi hf).const_mul (1-θ)
  have hr := (hi hg).const_mul θ
  have h := integral_mono ((hl.add hr).const_mul R) (hi hw) (fun u => hle (point x u))
  rw [integral_const_mul, integral_add' hl hr, integral_const_mul, integral_const_mul] at h
  exact h

theorem flat_mix [NeZero m] {a : Table 3} (ha : Positive a) (hp : 1 < p)
    (k : Fin 3) (i : Fin 2) (D : Window m) {t : ℝ} (ht : 0 ≤ t) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    fullScale a k i p * ((1-θ)*graphPay p b (base D i) (fun _ => t) +
      θ*graphPay p b (base D i) (fun _ => 1)) ≤ flat (tangentFee a p k i) i D t := by
  intro θ b
  simp only [flat, graphPay, weightSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ base D i
  · simp only [indicator_of_mem hx]
    exact avg_mix x (rootCost_continuous hp b t) (rootCost_continuous hp b 1)
      ((tangentFee_continuous a hp.le k i).comp (continuous_const.finInsertNth i continuous_id'))
      (tangent_mix ha hp k i ht)
  · simp [indicator_of_notMem hx]

end JointEntropy.Grid.Three

