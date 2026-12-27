import JointEntropy.FlowBalance
import JointEntropy.FacePullback
import JointEntropy.FaceScale
import JointEntropy.Angular
import JointEntropy.Critical

/-! A unit-face sufficient condition with the balance constraint *derived*
by minimization. Signed free coordinates and both signs of the physical
height are included. -/
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p C : ℝ} {s : Point n}

theorem smoothFaces_of_unit (ha : Positive a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (h : UnitFaces (scaledTable a p s) p C) : SmoothFaces a p s C := by
  intro u hd _ hu k t ht
  let g : Point n → Point n := fun x j => (t/s k)*s j*x j
  have hgm : Measurable g := by unfold g; fun_prop
  have hv := h (fun x => u (g x)) (facePullback_contDiff hd s (t/s k)) (fun x => hu _) k
  obtain ⟨c, hc, ht', hmap⟩ := faceLaw_scale hs k ht
  apply (ENNReal.mul_le_mul_iff_right hc ht').mp
  have hC : Measurable (fun x => ENNReal.ofReal (C * u x)) :=
    (measurable_const.mul hd.continuous.measurable).ennreal_ofReal
  have hF : Measurable (fun x => ∑ i, ENNReal.ofReal (faceTerm a p s u k t i x)) :=
    Finset.measurable_fun_sum _ fun i _ => (faceTerm_measurable ha hp hd s k t i).ennreal_ofReal
  have h₁ := lintegral_map (μ := boxFace (-1) 1 k 1) hC hgm
  have h₂ := lintegral_map (μ := boxFace (-1) 1 k 1) hF hgm
  change (boxFace (-1) 1 k 1).map g = _ at hmap
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h₁ h₂
  rw [h₁, h₂]
  refine hv.trans_eq ?_
  apply lintegral_congr
  intro x
  exact Finset.sum_congr rfl fun i _ => congrArg ENNReal.ofReal (faceTerm_pullback ha hp hd hs k ht i x)

theorem boxWins_of_balanced_unit [NeZero n] (hp : 1 ≤ p)
    (h : ∀ a : Table n, Positive a → InBalance a p → UnitFaces a p (∑ i, rowMean a p i)) :
    BoxWins n p := by
  apply boxWins_of_faces hp
  intro a ha
  obtain ⟨s, hs, _, hb⟩ := exists_balanced_scale ha hp
  have hu := h _ (scaled_positive ha p hs) hb
  rw [← unit_boxObjective, boxObjective_scaled ha hp hs, mul_one] at hu
  exact ⟨s, hs, smoothFaces_of_unit ha hp hs hu⟩

/-- The only inputs requested here are on unit faces of balanced tables.
The p = 1 case and the entire upper direction need no such input. -/
theorem sharp_of_balanced_unit (hn : 3 ≤ n)
    (h : ∀ p : ℝ, 1 < p → p ≤ R n → ∀ a : Table n, Positive a → InBalance a p →
      UnitFaces a p (∑ i, rowMean a p i)) : SharpIn n := by
  have : NeZero n := ⟨by omega⟩
  apply (sharp_iff_lower hn).mpr
  intro p ht
  rcases ht.1.eq_or_lt with he|hp
  · exact he ▸ linear_wins
  exact boxWins_of_balanced_unit hp.le (h p hp ((rect_greatest hn).2 ht))

end Teichmuller

