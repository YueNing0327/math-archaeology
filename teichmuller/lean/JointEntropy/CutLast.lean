import JointEntropy.CutDefs

/-! The terminal slab pays exactly one upper wall. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d m : ℕ} [NeZero m]

private theorem sum_terminal (i : Fin d) (g : Cell d m → ℝ)
    (hg : ∀ x a, g (update x i a) = g x) :
    (∑ x : Cell d m, if (x i).val+1 < m then (0:ℝ) else (m:ℝ)*g x) =
      ∑ x : Cell d m, g x := by
  let w (x : Cell d m) := if (x i).val+1 < m then (0:ℝ) else (m:ℝ)*g x
  have hm : 0 < m := NeZero.pos _
  let last : Fin m := ⟨m-1, by omega⟩
  have hw (x : Cell d m) : (∑ a, w (update x i a)) = (m:ℝ) * g x := by
    rw [Finset.sum_eq_single last]
    · unfold w
      rw [update_self, hg, ite_eq_right (show ¬last.val + 1 < m by unfold last; simp; omega)]
    · intro a _ ha
      unfold w
      rw [update_self, ite_eq_left (show a.val + 1 < m by
        have h : a.val ≠ m-1 := fun h => ha (Fin.ext h)
        omega)]
    · simp
  have h := sum_update i w
  simp_rw [hw] at h
  rw [← Finset.mul_sum] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') h.symm

theorem last_slab (i : Fin d) {f : Pt d → ℝ} (hf : Continuous f) :
    (∑ x : Cell d m, if (x i).val+1 < m then (0:ℝ)
      else (m:ℝ)*(∫ y in box x, f (update y i 1))) =
      ∫ y in unit d, f (update y i 1) := by
  let g (y : Pt d) := f (update y i 1)
  have hg : Continuous g := hf.comp (continuous_id'.update i continuous_const)
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hne : (m:ℝ)^d ≠ 0 := pow_ne_zero _ hm
  have hstep (x : Cell d m) (a : Fin m) : avg (update x i a) g = avg x g := by
    apply setIntegral_congr_fun (unit_measurable d)
    intro y _
    have he : update (point (update x i a) y) i 1 = update (point x y) i 1 := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp only [update_of_ne hj, point]
    exact congrArg f he
  rw [sum_terminal i (fun x => ∫ y in box x, g y) (by
    intro x a
    apply mul_left_cancel₀ hne
    rw [← avg_eq_box, ← avg_eq_box, hstep])]
  apply mul_left_cancel₀ hne
  rw [Finset.mul_sum]
  simp_rw [← avg_eq_box]
  exact mean_sum m hg

end JointEntropy.Grid

