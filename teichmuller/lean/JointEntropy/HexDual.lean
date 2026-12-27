import JointEntropy.Rectangle
import JointEntropy.SixEnvelope

/-! The dimension-six rectangle in the dual coordinate u = log(2/v).
The two exponential branches join at v = 1/8. Only the dual envelope
is truncated; the actual rectangle retains the fifth-root branch. -/
noncomputable section
open Set Teichmuller
namespace JointEntropy.Hex

variable {v x : ℝ}

private def four (u : ℝ) := 4*(Real.exp (u/4)-1)
private def five (u : ℝ) := 5*(Real.exp ((u+Real.log 2)/5)-1)-1

private theorem exp_support (a b : ℝ) :
    Real.exp a * (b-a+1) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rwa [← Real.exp_add, add_sub_cancel] at h

/-- The fifth-root branch lies below the fourth-root continuation at
all u, by averaging four copies of u/4 and one copy of log 2. -/
private theorem five_le_four (u : ℝ) : five u ≤ four u := by
  have h := exp_support ((u+Real.log 2)/5) (Real.log 2)
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  unfold four five
  linarith only [h, exp_support ((u+Real.log 2)/5) (u/4)]

private theorem five_support (s u : ℝ) :
    five s + Real.exp ((s+Real.log 2)/5)*(u-s) ≤ five u := by
  unfold five
  linarith only [exp_support ((s+Real.log 2)/5) ((u+Real.log 2)/5)]

private theorem log_join : Real.log 16 = 4*Real.log 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  norm_num

private theorem log_scale (hv : 0 < v) :
    Real.log (4/v) = Real.log (2/v) + Real.log 2 := by
  rw [← Real.log_mul (by positivity) (by norm_num)]
  congr 1
  ring

private theorem fifth_root (hv : 0 < v) :
    (4/v)^(1/(5:ℝ)) = Real.exp ((Real.log (2/v)+Real.log 2)/5) := by
  rw [Real.rpow_def_of_pos (by positivity), log_scale hv]
  congr 1
  ring

private theorem rect_formula (v : ℝ) :
    rectCap 6 v =
      if v ≤ 1/8 then 5*((4/v)^(1/(5:ℝ))-1)-1 else 4*((2/v)^(1/(4:ℝ))-1) := by
  norm_num [rectCap]

private theorem rect_log (hv : 0 < v) :
    rectCap 6 v =
      if Real.log (2/v) ≤ 4*Real.log 2 then four (Real.log (2/v)) else five (Real.log (2/v)) := by
  have h₄ : (2/v)^(1/(4:ℝ)) = Real.exp (Real.log (2/v)/4) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [rect_formula, fifth_root hv, h₄]
  change (if v ≤ 1/8 then five (Real.log (2/v)) else four (Real.log (2/v))) = _
  rcases lt_trichotomy v (1/8) with h|h|h
  · have ht : 4*Real.log 2 < Real.log (2/v) := by
      rw [← log_join]
      exact Real.log_lt_log (by norm_num) ((lt_div_iff₀ hv).mpr (by linarith only [h]))
    rw [ite_eq_left h.le, ite_eq_right ht.not_ge]
  · subst v
    norm_num only [show (2:ℝ)/(1/8) = 16 by norm_num, log_join, ite_eq_left le_rfl]
    rw [four, five, show (4*Real.log 2+Real.log 2)/5 = Real.log 2 by ring,
      show 4*Real.log 2/4 = Real.log 2 by ring, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  · have ht : Real.log (2/v) < 4*Real.log 2 := by
      rw [← log_join]
      exact Real.log_lt_log (by positivity) ((div_lt_iff₀ hv).mpr (by linarith only [h]))
    rw [ite_eq_right h.not_ge, ite_eq_left ht.le]

private theorem log_pos_of_volume (hv : v ∈ Ioc (0:ℝ) 1) : 0 < Real.log (2/v) :=
  Real.log_pos ((one_lt_div hv.1).mpr (by linarith only [hv.2]))

private theorem truncated_support (u : ℝ) : u + sixLine 1.04715 u ≤ five u := by
  have he : Real.exp ((sixTransition+Real.log 2)/5) = 1+1.04715 := by
    rw [show (sixTransition+Real.log 2)/5 = Real.log (1+1.04715) by
      unfold sixTransition; ring, Real.exp_log (by norm_num)]
  refine le_trans (le_of_eq ?_) (five_support sixTransition u)
  rw [five, he, sixLine, returnDual, ite_eq_right (by norm_num),
    Real.log_div (by norm_num) (by norm_num), sixTransition]
  ring

/-- On the entire physical rectangle, including the high-slope part
beyond the cutoff, the return dual is a lower bound. -/
theorem dual_le_rect (hv : v ∈ Ioc (0:ℝ) 1) :
    Real.log (2/v) + sixEnvelope (Real.log (2/v)) ≤ rectCap 6 v := by
  rw [rect_log hv.1, sixEnvelope, ite_eq_right (log_pos_of_volume hv).not_ge]
  split
  · unfold four
    exact le_of_eq (by ring)
  · split
    · unfold five
      exact le_of_eq (by ring)
    · exact truncated_support _

/-- Up to and including the cutoff, no price was lost in the dual. -/
theorem rect_eq_dual (hv : v ∈ Ioc (0:ℝ) 1) (h : 4/(1+1.04715:ℝ)^5 ≤ v) :
    rectCap 6 v = Real.log (2/v) + sixEnvelope (Real.log (2/v)) := by
  have hv' := hv.1
  have hcap : Real.log (2/v) ≤ sixTransition := by
    have h' : 4/v ≤ (1+1.04715:ℝ)^5 := by
      rw [div_le_iff₀ hv', mul_comm]
      exact (div_le_iff₀ (by norm_num)).mp h
    have hc := Real.log_le_log (by positivity) h'
    rw [log_scale hv', Real.log_pow] at hc
    simp only [Nat.cast_ofNat] at hc
    exact le_sub_iff_add_le.mpr hc
  rw [rect_log hv', sixEnvelope, ite_eq_right (log_pos_of_volume hv).not_ge, ite_eq_left hcap]
  split
  · unfold four
    ring
  · unfold five
    ring

/-- A tangent from any point of the fifth-root branch undershoots
both physical branches, even when its slope exceeds the dual cutoff. -/
theorem rect_tangent (hx : x ∈ Ioc (0:ℝ) (1/8)) (hv : v ∈ Ioc (0:ℝ) 1) :
    5*((4/x)^(1/(5:ℝ))-1)-1 + (4/x)^(1/(5:ℝ))*(Real.log (2/v)-Real.log (2/x))
      ≤ rectCap 6 v := by
  rw [fifth_root hx.1, rect_log hv.1]
  refine (five_support (Real.log (2/x)) (Real.log (2/v))).trans ?_
  split
  · exact five_le_four _
  · exact le_rfl

end JointEntropy.Hex
