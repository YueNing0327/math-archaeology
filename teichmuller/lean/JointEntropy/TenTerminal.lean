import JointEntropy.TenSupport
import JointEntropy.TenContact
import JointEntropy.TenLong
import JointEntropy.TenDual

/-! Select the true slope by stationarity, not floating-point contact.
We only need the two functions ordered at the selected width. Hence
no separate uniqueness or equality-at-contact argument is required. -/
open Set Teichmuller
namespace JointEntropy.Ten
variable {p x v : ℝ}

private theorem short_support (hp : p ∈ Icc (6.208:ℝ) 6.21) (hs : RectTest 10 p)
    (hx : Contact p x) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ Real.log (2/v) + B (root x-1) (Real.log (2/v)) := by
  have hx' : x ∈ Ioc (0:ℝ) 0.2 :=
    ⟨by linarith only [hx.1.1], by linarith only [hx.1.2]⟩
  have hx1 : x ∈ Ioc (0:ℝ) 1 := ⟨hx'.1, by linarith only [hx'.2]⟩
  have hcap : heightFactor p x ≤ 8*(root x-1) := by
    have h := (hs.2 x hx1).trans (rectCap_le_cost (by decide : 3 ≤ 10) hx1
      (b := 1) (by norm_num))
    norm_num [rectCost, root] at h ⊢
    linarith only [h]
  have he : 8*Real.log (1+(root x-1)) = Real.log (2/x) := by
    rw [show 1+(root x-1) = root x by ring, root,
      Real.log_rpow (div_pos (by norm_num) hx'.1)]
    ring
  have hq := contact_admissible hx
  have hq' : 0 < root x-1 := by linarith only [hq.1]
  have hprice := B_affine hq (right_mem_Icc.mpr hq'.le) (Real.log (2/v))
  have hc : (root x-1)*T (root x-1) = C (root x-1)-E (root x-1) :=
    mul_div_cancel₀ _ hq'.ne'
  have hslope := height_support hp hx' hv
  rw [hx.2] at hslope
  unfold C at hc
  linarith only [hcap, hprice, hc, hslope, congrArg (fun t => root x*t) he]

theorem terminal (hp : p ∈ Icc (6.208:ℝ) 6.21) (hs : RectTest 10 p)
    (hx : Contact p x) : governs (root x-1) p := by
  have hq := contact_admissible hx
  refine ⟨hq, fun v hv => ?_⟩
  rcases le_total (0.173*(1-v)/v) (Real.log 2) with h | h
  · exact long_line hq (T_bounds hq) hp hv h
  have ht : v ≤ 0.2 := by
    linarith only [(le_div_iff₀ hv.1).mp h, mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hv.1.le]
  have he : terminalTime v = Real.log (2/v) := by
    rw [terminalTime, min_eq_left h, Real.log_div (by norm_num) hv.1.ne']
    ring
  rw [he]
  exact short_support hp hs hx ⟨hv.1,ht⟩

theorem at_endpoint : ∃ q, governs q (R 10) := by
  obtain ⟨x,hx⟩ := contact_exists ten_range
  exact ⟨_,terminal ten_range (rect_greatest (by decide : 3 ≤ 10)).1 hx⟩

end JointEntropy.Ten
