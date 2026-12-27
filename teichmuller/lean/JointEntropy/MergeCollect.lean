import JointEntropy.MergeWall
import JointEntropy.MergePower
import JointEntropy.MergeMeanBase
import JointEntropy.MergeFence

/-! Mix both payments on the same track before averaging over its base
cell. In particular the second wall is counted only on noninitial rows. -/

noncomputable section
open MeasureTheory Set Teichmuller
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {p : ℝ} {a : Table (d+2)}

/-- A two-price linear combination valid for every jump, including the
last one against the exterior. -/
private theorem fence_mix (S : Set (Fin m)) (u v : ℝ → ℝ) (a b : ℝ)
    (h : ∀ s, 0 ≤ s → a*u s + b ≤ v s) :
    a*fence S u + b*fence S (fun _ => 1) ≤ fence S v := by
  rw [fence, fence, fence, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, mul_one, ← add_mul]
  exact mul_le_mul_of_nonneg_right (h _ (by unfold edgeTop; positivity)) (abs_nonneg _)

private def gate (l : ℝ) : ℝ := if 0 < l then 1 else 0

private theorem gate_mul (l v : ℝ) : gate l * v = if 0 < l then v else 0 := by
  simp [gate, ite_mul]

/-- At one base point y, the coefficients of all four root costs are
independent of y. This is the form in which we can average the costs. -/
private theorem collect_point [NeZero m] (ha : Positive a) (hp : p ∈ Icc (5:ℝ) 6.07)
    (k : Fin (d+2)) (i : Fin (d+1)) (S : Set (Fin m)) (y : Pt d) :
    let θ := tilt (core a k i) (crossIndex k i)
    let c := baseCoeff a k i
    let R := fullScale a k i p
    let l := volume.real (strip S)
    let v := height 0.173 (strip S)
    (R*(1-θ)*gate l) * rootCost p c (l-v) y +
      (R*(1-θ)*0.52*gate v) * rootCost p c (11.48*v) y +
      (R*(1-θ)*0.48*gate v) * rootCost p c 0 y +
      (R*θ*(gate l + gate v)) * rootCost p c 1 y ≤
      fence S (fun t => tangentFee a p k i (i.insertNth t y)) := by
  intro θ c R l v
  have hp' : 1 < p := by linarith only [hp.1]
  have ha' : 0 ≤ core a k i := relative_nonneg ha _
  have hc : 0 ≤ c := merged_nonneg ha' _
  have hdiag : 0 < 1+core a k i (crossIndex k i) := add_pos_of_pos_of_nonneg zero_lt_one (ha' _)
  have hθ : 0 ≤ θ := div_nonneg (ha' _) hdiag.le
  have hθ' : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one hdiag).mpr (le_add_of_nonneg_left zero_le_one))
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (ha _ _).le _)
    (Real.rpow_nonneg hdiag.le _)
  have hW : 0 ≤ rootCost p c 1 y := Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg zero_le_one _) (powerSum_nonneg p hc _)) _
  let W (s : ℝ) := rootCost p c s y
  have ht (s : ℝ) (hs : 0 ≤ s) :
      R*(1-θ) * W s + (R*θ*W 1) ≤ tangentFee a p k i (i.insertNth s y) := by
    rw [mul_assoc, mul_assoc, ← mul_add]
    exact tangent_mix ha hp' k i hs y
  have hpay : gate l * W (l-v) + gate v * (0.52*W (11.48*v) + 0.48*W 0) ≤ fence S W := by
    rw [gate_mul, gate_mul]
    have he : W = endpointWeight p 1 (powerSum p c y) := by
      ext s
      simp [W, rootCost, endpointWeight]
    rw [he]
    exact fence_pay hp (powerSum_nonneg p hc y) S
  have hcount : gate l + gate v ≤ fence S (fun _ => 1) := fence_count S
  refine le_trans ?_ (fence_mix S W _ _ _ ht)
  have hlin := add_le_add (mul_le_mul_of_nonneg_left hpay (mul_nonneg hR hθ'))
    (mul_le_mul_of_nonneg_left hcount (mul_nonneg (mul_nonneg hR hθ) hW))
  refine le_trans (le_of_eq ?_) hlin
  unfold W
  ring

/-- A comparison of linear combinations under the common cell average.
No resampling or independent copy of any coordinate is introduced. -/
private theorem avg_four (x : Cell d m) {f g h j w : Pt d → ℝ} {a b c d' : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hj : Continuous j)
    (hw : Continuous w)
    (hle : ∀ y, a*f y + b*g y + c*h y + d'*j y ≤ w y) :
    a*avg x f + b*avg x g + c*avg x h + d'*avg x j ≤ avg x w := by
  have hi {q : Pt d → ℝ} (hq : Continuous q) :
      Integrable (fun u => q (point x u)) (volume.restrict (unit d)) :=
    unit_integrable (hq.comp (show Continuous (point x) by unfold point; fun_prop))
  have ha := (hi hf).const_mul a
  have hb := (hi hg).const_mul b
  have hc := (hi hh).const_mul c
  have hd := (hi hj).const_mul d'
  have H := integral_mono (((ha.add hb).add hc).add hd) (hi hw)
    (fun u => hle (point x u))
  rw [integral_add' ((ha.add hb).add hc) hd, integral_add' (ha.add hb) hc,
    integral_add' ha hb] at H
  simp only [integral_const_mul] at H
  exact H

private theorem collect_average [NeZero m] (ha : Positive a) (hp : p ∈ Icc (5:ℝ) 6.07)
    (k : Fin (d+2)) (i : Fin (d+1)) (S : Set (Fin m)) (x : Cell d m) :
    let θ := tilt (core a k i) (crossIndex k i)
    let c := baseCoeff a k i
    let R := fullScale a k i p
    let l := volume.real (strip S)
    let v := height 0.173 (strip S)
    (R*(1-θ)*gate l) * avg x (rootCost p c (l-v)) +
      (R*(1-θ)*0.52*gate v) * avg x (rootCost p c (11.48*v)) +
      (R*(1-θ)*0.48*gate v) * avg x (rootCost p c 0) +
      (R*θ*(gate l + gate v)) * avg x (rootCost p c 1) ≤
      avg x (fun y => fence S (fun t => tangentFee a p k i (i.insertNth t y))) := by
  intro θ c R l v
  have hp' : 1 < p := by linarith only [hp.1]
  have hr := rootCost_continuous hp' c
  refine avg_four x (hr _) (hr _) (hr _) (hr _) ?_ (collect_point ha hp k i S)
  unfold fence
  refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
  exact (tangentFee_continuous a hp'.le k i).comp (continuous_const.finInsertNth i continuous_id')

/-- The two counts are the numbers of occupied and bad tracks. The
ordinary root costs retain coefficients 1-θ; θ only multiplies the
constant-height costs for these same two collections. -/
theorem mix_wall [NeZero m] (ha : Positive a) (hp : p ∈ Icc (5:ℝ) 6.07)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    let θ := tilt (core a k i) (crossIndex k i)
    let c := baseCoeff a k i
    let D := foot A i
    let I := tracks A i
    let E := badBase I
    fullScale a k i p *
      ((1-θ)*(graphPay p c D (firstHt I) + payTwo p c E (secondHt I)) +
        θ*(graphPay p c D (fun _ => 1) + graphPay p c E (fun _ => 1))) ≤
      (m:ℝ)^d * gridCost (tangentFee a p k i) i A := by
  intro θ c D I E
  rw [gridCost_fence _ (tangentFee_continuous a (by linarith only [hp.1]) k i)]
  simp only [payTwo, graphPay, weightSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  refine le_trans (le_of_eq ?_) (collect_average ha hp k i (slices A i x) x)
  simp only [Set.indicator_apply, D, E, I, foot, tracks, badBase, rowLength, firstHt,
    firstHeightAt, secondHt, mem_ofPred_eq, ← gate_mul, θ, c]
  ring

end JointEntropy.Grid
end
