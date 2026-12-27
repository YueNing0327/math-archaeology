import JointEntropy.TenContact
import JointEntropy.HexRange

/-! The actual rectangle comparison is used all the way to the cap.
Past the cap the tangent to the loss at the cap width already suffices. -/
noncomputable section
open Teichmuller Set
namespace JointEntropy.Hex
variable {p v : ℝ}

def cut : ℝ := 4/(1+1.04715)^5

theorem cut_slope : sixEnvelopeSlope (Real.log (2/cut)) = 1.04715 := by
  have he : Real.log (2/cut) = sixTransition := by
    rw [cut, show (2:ℝ)/(4/(1+1.04715)^5) = (1+1.04715)^5/2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
    rfl
  rw [he, sixEnvelopeSlope, min_eq_right (by linarith only [sixTransition_lower] :
    (sixTransition+Real.log 2)/5 ≤ sixTransition/4)]
  rw [show (sixTransition+Real.log 2)/5 = Real.log (1+1.04715) by unfold sixTransition; ring,
    Real.exp_log (by norm_num)]
  norm_num

private theorem small_support (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hs : RectTest 6 p) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ Real.log (2/v)+sixEnvelope (Real.log (2/v)) := by
  rcases le_total cut v with hw|hw
  · exact (hs.2 v hv).trans_eq (rect_eq_dual hv hw)
  have hc : cut ∈ Ioc (0:ℝ) 0.2 := by norm_num [cut]
  have hc' : cut ∈ Ioc (0:ℝ) 1 := ⟨hc.1,by linarith only [hc.2]⟩
  have h₁ := (hs.2 cut hc').trans_eq (rect_eq_dual hc' le_rfl)
  have h₂ := height_support hp hc ⟨hv.1,hw.trans hc.2⟩
  have hm : Ten.grad p cut ≤ 1+1.04715 :=
    ((grad_mono hp hc (by norm_num : (0.111255:ℝ) ∈ Ioc (0:ℝ) 0.2) small_cut).trans
      (Ten.grad_mono_p hs.1 hp.2 (by norm_num))).trans small_slope
  have hz := sub_nonneg.mpr (Real.log_le_log (div_pos (by norm_num : (0:ℝ)<2) hc.1)
    (div_le_div_of_nonneg_left (by norm_num) hv.1 hw))
  have hd := sixEnvelope_support (Real.log (2/cut)) (Real.log (2/v))
  rw [cut_slope] at hd
  linarith only [h₁,h₂,hd,mul_le_mul_of_nonneg_right hm hz]

def time (v : ℝ) := -Real.log v + min (Real.log 2) (0.157*(1-v)/v)

private theorem terminal_at (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor (R 6) v ≤ time v + sixNegative (time v) := by
  rcases le_total (0.157*(1-v)/v) (Real.log 2) with hc|hc
  · rw [time, min_eq_right hc]
    exact long_line ⟨by linarith only [six_range.1],six_range.2⟩ hv hc
  have hu : time v = Real.log (2/v) := by
    rw [time, min_eq_left hc, Real.log_div (by norm_num) hv.1.ne']
    ring
  have hl : 4*Real.log (1+0.535) < Real.log (2/v) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) ((lt_div_iff₀ hv.1).mpr (by linarith only [width_le hv hc]))
  have hh : sixT₁ < time v := by rw [hu]; exact hl
  have ha := sixA_bounds.1
  have ht := sixT₁_bounds.1
  rw [sixNegative, ite_eq_right (by linarith only [hh,ha,ht]), ite_eq_right (by linarith only [hh,ha,ht]),
    ite_eq_right (by linarith only [hh,ht]), ite_eq_right hh.not_ge, hu]
  exact small_support six_range (rect_greatest (by decide : 3 ≤ 6)).1 hv

theorem terminal (hp : p ∈ Icc (1:ℝ) (R 6)) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ time v + sixNegative (time v) :=
  (heightFactor_mono hp.1 hp.2 hv).trans (terminal_at hv)

end JointEntropy.Hex
