import JointEntropy.ThreeSplit
import JointEntropy.ThreeCost

/-! Signed cell accounting. The rise of the weight along a cell
is paid just once; only entrances and the wall at zero remain. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Three
variable {m : ℕ} [NeZero m] {g : Pt 2 → ℝ} {w : Fin 2 → Pt 2 → ℝ}

theorem margin_sum (hg : Continuous g) (w : Fin 2 → Pt 2 → ℝ) (A : Board m) :
    weightSum (margin g w) A =
      (m:ℝ) * (∫ y in region A, g y) - ∑ i, weightSum (delta (w i) i) A := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := region_avg A hg
  rw [weightSum_eq] at h
  simp only [margin, weightSum_eq, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [h, Finset.sum_comm]
  field_simp

theorem net_iff (hg : Continuous g) (w : Fin 2 → Pt 2 → ℝ) (A : Board m) :
    (∫ y in region A, g y) ≤ (∑ i, gridCost (w i) i A) ↔
      weightSum (margin g w) A ≤ ∑ i, fenceNet (w i) i A := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [margin_sum hg]
  simp only [fenceNet, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sub_le_sub_iff_right, mul_le_mul_iff_right₀ hm]

theorem signed_fill (h : Rectangles g w)
    (hn : ∀ x : Cell 2 m, 0 ≤ margin g w x)
    (hw : ∀ (A : Board m) (i : Fin 2), floorSum (w i) i (project A) ≤ fenceNet (w i) i A)
    (A : Board m) : weightSum (margin g w) A ≤ ∑ i, fenceNet (w i) i A := by
  apply split_induction (fun U : Board m =>
    weightSum (margin g w) U ≤ ∑ i, fenceNet (w i) i U) _ _ _ A
  · simp [weightSum, fenceNet, gridCost, gridVar, after]
  · intro U hU
    refine le_trans ?_ ((h m (project U) hU).trans (Finset.sum_le_sum fun i _ => hw U i))
    unfold weightSum
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ U
    · have hf : x ∈ frame (project U) := fun i _ => ⟨x,hx,rfl⟩
      rw [indicator_of_mem hx, indicator_of_mem hf]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun x _ => hn x) _
  · intro U i j hj h₁ h₂
    have he (l : Fin 2) : fenceNet (w l) l U =
        fenceNet (w l) l {x | x ∈ U ∧ x i < j} +
        fenceNet (w l) l {x | x ∈ U ∧ j < x i} := by
      rw [fenceNet, split_cost U i j hj, split_weight U i j hj]
      unfold fenceNet
      ring
    rw [split_weight U i j hj]
    simp_rw [he, Finset.sum_add_distrib]
    exact add_le_add h₁ h₂

end JointEntropy.Grid.Three
