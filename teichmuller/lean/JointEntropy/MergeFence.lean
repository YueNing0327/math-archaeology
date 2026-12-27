import JointEntropy.MergeDefs
import JointEntropy.MergeGaps
import JointEntropy.MidShare

/-! Convert the geometric gap bound into separate bills for occupied and
noninitial grid rows. The comparison uses the physical endpoint increment
and counts a second wall only for strictly positive displacement. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid
variable {m : ℕ} {p Y : ℝ}

private theorem height_bounds_fence (S : Set (Fin m)) :
    height 0.173 (strip S) ∈ Icc (0:ℝ) (volume.real (strip S) / 2) := by
  obtain ⟨hl, hu⟩ := height_at_bounds (d := 0.173) (by norm_num) (strip S)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hl, hu.trans_eq (by field_simp)⟩

private theorem fence_nonneg (S : Set (Fin m)) {w : ℝ → ℝ} (h : ∀ t, 0 ≤ t → 0 ≤ w t) :
    0 ≤ fence S w := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (h _ ?_) (abs_nonneg _)
  unfold edgeTop
  positivity

theorem fence_pay [NeZero m] (hp : p ∈ Icc (5:ℝ) 6.07) (hY : 0 ≤ Y) (S : Set (Fin m)) :
    let l := volume.real (strip S)
    let v := height 0.173 (strip S)
    let w := endpointWeight p 1 Y
    (if 0 < l then w (l-v) else 0) +
      (if 0 < v then 0.52*w (11.48*v) + 0.48*w 0 else 0) ≤ fence S w := by
  intro l v w
  have hw : MonotoneOn w (Ici 0) :=
    endpointWeight_mono (by linarith only [hp.1]) zero_le_one hY
  have hw0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t :=
    Real.rpow_nonneg (add_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg ht _)) hY) _
  obtain ⟨hv0, hv1⟩ := height_bounds_fence S
  change 0 ≤ v at hv0
  change v ≤ l/2 at hv1
  by_cases hl : 0 < l
  · rw [ite_eq_left hl]
    obtain ⟨g, hg0, hg, hgap⟩ := fence_gap (S := S) hl
    refine le_trans ?_ (hgap w hw hw0)
    change _ ≤ w (l+g) + (if 0 < v then w g else 0)
    by_cases hv : 0 < v
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hp' : p ∈ Icc (5:ℝ) 6.21 := ⟨hp.1, hp.2.trans (by norm_num)⟩
      have h := mid_endpoint_payment hp' zero_le_one hY hv0 hv1 hg
      rw [show (1:ℝ)-0.52=0.48 by norm_num] at h
      rw [← add_assoc]
      exact h
    · rw [ite_eq_right hv, ite_eq_right hv, add_zero, add_zero]
      exact hw (show 0 ≤ l-v by linarith) (show 0 ≤ l+g by linarith) (by linarith)
  · have hv : ¬0 < v := by linarith
    rw [ite_eq_right hl, ite_eq_right hv, add_zero]
    exact fence_nonneg S hw0

theorem fence_count [NeZero m] (S : Set (Fin m)) :
    (if 0 < volume.real (strip S) then (1:ℝ) else 0) +
      (if 0 < height 0.173 (strip S) then (1:ℝ) else 0) ≤ fence S (fun _ => 1) := by
  by_cases hl : 0 < volume.real (strip S)
  · rw [ite_eq_left hl]
    obtain ⟨g, _, _, hgap⟩ := fence_gap (S := S) hl
    exact hgap (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one)
  · have hv : ¬0 < height 0.173 (strip S) := by
      linarith only [hl, (height_bounds_fence S).2]
    rw [ite_eq_right hl, ite_eq_right hv, add_zero]
    exact fence_nonneg S (fun _ _ => zero_le_one)

end JointEntropy.Grid

