import JointEntropy.SeptBridge
import JointEntropy.SeptProjection
import JointEntropy.SeptSmall
import JointEntropy.SeptSmallBudget
import JointEntropy.SeptFunded
import JointEntropy.Endpoint

/-! The same graph is used for every choice of η. The empty second
layer is handled before applying the positive-width budget. -/
open Set MeasureTheory
namespace JointEntropy.Sept
open Grid.Adaptive (H₂ D₀ S SheetTest)
variable {p q : ℝ}

theorem can_pay (hp : p ∈ Icc (7.140:ℝ) 7.141) : Grid.Narrow.CanPay p plan.α plan.A :=
  fun hY hv hl hg => seven_endpoint_payment hp zero_le_one hY hv hl hg

private theorem h₂_nonneg {z η : ℝ} (hp : 1 < p) (hz : 0 < z) (hη : 0 ≤ η) :
    0 ≤ H₂ plan η p z := by
  have hg : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have hg' : midShortR p z > 0 := by unfold midShortR; positivity
  have ht : Grid.Adaptive.R₂ plan η p z ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right
      (div_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hη plan.pos.le) _)))
        (neg_nonpos.mpr hg.le)
  exact div_nonneg (mul_nonneg (mul_nonneg plan.ratio.1 plan.pos.le) (sub_nonneg.mpr ht))
    (mul_nonneg hg.le (mul_nonneg (by positivity) hg'.le))

theorem sheet_of_funding (hq : admissible q) (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hmid : ∀ {z b : ℝ}, z ∈ Icc (2.65:ℝ) 20 → b ∈ Ioc (0:ℝ) 1 → Funded p z b) :
    SheetTest plan (tariff hq) p := by
  intro U I R L z hU hlen hS hUs hR hs hI hf hz
  refine ⟨?_,projection hU hlen hS hUs hR hs hI hq⟩
  let b := Grid.Narrow.badWidth U I
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hp' : 1 < p := by linarith only [hp.1]
  have hT : 0.284 ≤ T q := by linarith only [(T_bounds hq).1]
  rcases le_total z 2.65 with h|h
  · refine ⟨0, le_rfl, ?_⟩
    obtain ⟨_,h₂,hD,hs'⟩ := coefficients_zero hp' hz
    rw [h₂,hD,hs']
    exact small_plane hU hlen hS hUs hR hs hI hf hq hp ⟨hz,h⟩ rfl
      (fun _ _ hb0 hl hv => row_paid hp ⟨hz,h⟩ ⟨hb0,hb.2⟩ hl hv)
  rcases le_total 20 z with h'|h'
  · refine ⟨0.55,by norm_num,?_⟩
    obtain ⟨h₁,h₂,hD,hs'⟩ := tail_coefficients_eq hp' hz
    rw [h₁,h₂,hD,hs']
    exact seven_tail hU hlen hS hUs hR hs hI hq hT hp h' rfl
  have hh : 0 ≤ midShortH p z := by
    rw [(mid_coefficients_eq hp' hz).1]
    exact (mid_physical_signs hp' hz).1
  rcases hb.1.eq_or_lt with hb0|hb0
  · obtain ⟨η,L',_,hη,_,_,_,hl,hl',_⟩ := hmid ⟨h,h'⟩ (right_mem_Ioc.mpr zero_lt_one)
    refine ⟨η,hη,?_⟩
    rw [show Grid.Narrow.badWidth U I = 0 from hb0.symm]
    exact empty_layer_balance hU hlen hS hUs hR hs hI hq hT hb0.symm hh (hl.le.trans hl')
  obtain ⟨η,L',N,hη,ha,hD,hs',hl,hl',hn,hn',ht⟩ := hmid ⟨h,h'⟩ ⟨hb0,hb.2⟩
  exact ⟨η,hη,large_budget hU hlen hS hUs hR hs hI hq hT ⟨hp',hp.2⟩ rfl
    ⟨hb0,hb.2⟩ hh (h₂_nonneg hp' hz hη) ha hD hs' hl hl' hn hn' ht⟩

end JointEntropy.Sept
