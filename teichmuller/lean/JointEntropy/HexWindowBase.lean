import JointEntropy.HexWindowDefs
import JointEntropy.Demand

/-! Interpolating the two kernel prices and transporting the
zero-height estimate from the left edge of a six-dimensional cell. -/
open Set
namespace JointEntropy.Hex

variable {a a₀ D s L N k md mg e g l r b : ℝ}

private theorem mode_bounds (h : Modes md mg) : 0 ≤ md ∧ md ≤ mg := by
  rcases h with ⟨h,hg⟩ | ⟨h,hg⟩
  · exact ⟨hg.1.trans_eq h.symm,h.le⟩
  · exact ⟨h.ge,h.le.trans hg.1⟩

/-- The product, rather than the quotient alone, determines both
weights. In particular the selected price is valid also when W=0. -/
private theorem choose_weight {W c : ℝ} (hw : 0 ≤ W) (hc : 0 ≤ c) :
    ∃ m ∈ Icc (0:ℝ) 0.30, W*m = min (0.30*W) c := by
  let x := min (0.30*W) c
  refine ⟨x/W, ⟨div_nonneg (le_min (mul_nonneg (by norm_num) hw) hc) hw, ?_⟩, ?_⟩
  · rcases hw.eq_or_lt with h|h
    · rw [← h, div_zero]
      norm_num
    exact (div_le_iff₀ h).mpr (min_le_left _ _)
  rcases hw.eq_or_lt with h|h
  · rw [← h, zero_mul, mul_zero, min_eq_left hc]
  exact mul_div_cancel₀ _ h.ne'

theorem Window.weights {W C d R : ℝ} (hw : Window a a₀ D s L N k md mg e g l r)
    (hb : b ∈ Icc l r) (hW : 0 ≤ W) (hR : L ≤ R)
    (hN : N ≤ L-C*W+d*min (0.30*W) (l*md)) :
    ∃ m ∈ Icc (0:ℝ) 0.30, W*(C-d*m) ≤ R-quota L N b ∧ W*m ≤ b*md := by
  have hmd := (mode_bounds hw.modes).1
  obtain ⟨m, hm, hx⟩ := choose_weight hW (mul_nonneg hw.hl hmd)
  refine ⟨m, hm, ?_, hx.trans_le ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hb.1 hmd))⟩
  have hq : quota L N b ≤ N := min_le_right _ _
  linarith only [hR, hN, hq, congrArg (d * ·) hx]

theorem Window.zero_mono {A D' : ℝ} (hw : Window a a₀ D s L N k md mg e g l r)
    (hb : b ∈ Icc l r) (ha : a₀ ≤ A) (hd : D ≤ D') :
    (1-b)*mg+b*md+e*(1-b) ≤ A*Real.log (1+D'*b/A) := by
  have ha' := hw.h₀.trans_le ha
  have hq := mul_nonneg hw.hD.le hw.hl
  have hq' : D*l ≤ D'*b := mul_le_mul hd hb.1 hw.hl (hw.hD.le.trans hd)
  refine le_trans ?_ ((hw.zero.trans (reserve_mono hw.h₀ ha hq)).trans ?_)
  · linarith only [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr (mode_bounds hw.modes).2),
      mul_nonneg (sub_nonneg.mpr hb.1) hw.he.1]
  have h₀ := div_nonneg hq ha'.le
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hq' ha'.le) _)) ha'.le

end JointEntropy.Hex
