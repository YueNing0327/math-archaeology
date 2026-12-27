import JointEntropy.Attach
import JointEntropy.LongBox
import JointEntropy.LongLimit
import JointEntropy.Strip
import JointEntropy.RectWidths

/-! Upper half of the all-dimensional theorem, in the original model.
The box lower bound is uniform over all positions and side lengths. We
attach one strip to the positive face; its lower face cancels with the
old face. Mirroring this strip in the other orthants is unnecessary.
-/
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {p : ℝ}

/-- Every strictly supercritical exponent admits *one* strictly positive
table and *one* finite-perimeter set beating *every* axis-parallel box. -/
theorem above_rectangle (hn : 3 ≤ n) (hp : R n < p) : Defeat n p := by
  have : NeZero n := ⟨by omega⟩
  have hp1 : 1 < p := by linarith only [hp, (rect_bounds hn).1]
  obtain ⟨v, β, hv, hβ, hgap⟩ := violating_widths hn hp
  have hlast := (hβ (n-1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
  obtain ⟨c, d, hc, hd, hex⟩ := step_parameters hp1 hv hlast hgap
  obtain ⟨hboxes, hbottom, hsub⟩ := strip_geometry hn hv hd hβ
  have ha := longTable_nonneg hn hp1 hc
  have hu : ∀ i, (-1 : Point n) i < (1 : Point n) i := by intro i; norm_num
  have hstep : extraCharge (longTable n p c) p (stripLo n v β) (stripHi n d β) 0 <
      baseRate n p c := by
    rw [strip_charge hn hp1 hc hv hd hβ]
    exact add_lt_of_neg_right _ hex
  obtain ⟨E, hmoment, hstrict⟩ := attach_defeat ha hp1.le hu hboxes 0 hbottom hsub
    (long_unit hn hp1 hc).le hstep
  exact defeat_of_uniform_gap ha hp1.le hmoment hstrict (long_box_lower hn hp1 hc)

/-- Necessary condition on the *unrestricted* optimal-box assertion. -/
theorem boxWins_le_rectangle (hn : 3 ≤ n) (hw : BoxWins n p) : p ≤ R n :=
  le_of_not_gt fun h => (above_rectangle hn h).not_boxWins hw

theorem boxWins_rectTest (hn : 3 ≤ n) (hp : 1 ≤ p) (hw : BoxWins n p) : RectTest n p :=
  (rect_iff hn hp).mpr (boxWins_le_rectangle hn hw)

end Teichmuller
