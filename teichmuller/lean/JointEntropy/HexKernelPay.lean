import JointEntropy.HexLargeDefs
import JointEntropy.HexKernelTable
import JointEntropy.HexRoof
import JointEntropy.HexRewardPair
import JointEntropy.HexOldFit

/-! The auxiliary concave envelope is used only for the law of
heights. Its scale multiplier is restored on the physical grid. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Hex
open Grid.Refined (Fits rawCharge)
variable {old : Bool} {Q C d p m ξ b R : ℝ}

def top (old : Bool) (Q a m : ℝ) : ℝ → ℝ :=
  if old then oldRoof a m else roof a m (kCap Q)
def charge (old : Bool) (Q a m p ξ u : ℝ) := factor old p ξ * top old Q a m u

theorem factor_nonneg (old : Bool) (hp : 1 < p) (hξ : 0 ≤ ξ) :
    0 ≤ factor old p ξ := by
  cases old
  · exact zero_le_one
  · exact old_nonneg hp hξ

private theorem old_values (ht : Triple true Q C d) : C = 0.974 ∧ d = 0.4 := by
  simp [Triple] at ht
  exact ht.2

theorem table_domination (ht : Triple old Q C d) (hm : m ∈ Icc (0:ℝ) 0.30) :
    Domination (top old Q (C-d*m) m) (C-d*m) m := by
  cases old
  · exact roof_domination (valid_roof ht hm)
  · obtain ⟨rfl,rfl⟩ := old_values ht
    exact oldRoof_domination (by linarith only [hm.2]) hm.1 (by linarith only [hm.1])

theorem charge_fits (ht : Triple old Q C d) (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hm : m ∈ Icc (0:ℝ) 0.30) (hξ : 0 ≤ ξ) (hc : Q = 0 ∨ ξ ≤ Q) :
    Fits p ξ (charge old Q (C-d*m) m p ξ) := by
  have hp' : 1 < p := by linarith only [hp.1]
  refine ⟨continuous_const.mul ?_,?_,?_⟩
  · cases old
    · exact roof_continuous _ _ _
    · exact oldRoof_continuous _ _
  · rw [charge,(table_domination ht hm).zero,mul_zero]
  intro u hu y hy
  have hc' := hc.imp_right (fun h => hy.2.trans h)
  have hi := kernel_bound ht hp hu hy.1 hc' hm
  cases old
  · rw [charge, show factor false p ξ = 1 by rfl, one_mul]
    exact le_min (refined_left hp hu hy.1) (le_min hi (cap_bound hp' hu hy.1 hc'))
  · exact (old_fit hp' hξ hu hy).trans (mul_le_mul_of_nonneg_left
      (le_min (kernel_left hp hu) (le_min hi (kernel_right hp hu))) (old_nonneg hp' hξ))

theorem rate_window : ρ ∈ Ioc (0:ℝ) 0.114 := by
  have ht : 0 < 2*Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact ⟨div_pos (by norm_num) ht, (div_le_iff₀ ht).mpr (by linarith only [Real.log_two_gt_d9])⟩

theorem charge_bound {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (ht : Triple old Q C d) (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hm : m ∈ Icc (0:ℝ) 0.30) (hξ : 0 ≤ ξ)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (he : Grid.Six.badWidth U I = b) (hb : 0 < b) :
    let ν := (volume : Measure ℝ).restrict U
    let v := fun y => height 0.157 (I y)
    rawCharge (charge old Q (C-d*m) m p ξ) b ν v ≤
      b*(factor old p ξ * ∫ x in Ioo 0 R, reward (C-d*m) m (occ (badLaw ν v) (rows I) x)) := by
  intro ν v
  have hdef : ∀ y, v y = prefixHeight (volume.restrict (Ioo 0 R)) (rate 0.157) initialRow
      (rows I y) := row_height hR hs hI (by norm_num)
  have h01 : ∀ y x, rows I y x = 0 ∨ rows I y x = 1 := fun y => rowIndicator_binary (I y)
  obtain ⟨hmv,hi,hv,hgeo⟩ := initial_data (δ := ν) rate_window.1.le (rows_measurable hI) h01 hdef
  have hfin : (range v).Finite := (hf.image (height 0.157)).subset
    (by rintro _ ⟨y,rfl⟩; exact ⟨_,mem_range_self y,rfl⟩)
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) R)) := ⟨by simp⟩
  obtain ⟨hprob,_,_,hlevel⟩ := bad_data hmv hi hv hb he
  have hw := reward_bound (ν := badLaw ν v) (table_domination ht hm)
    ⟨rate_window.1.le,by linarith only [rate_window.2]⟩ (rows_measurable hI) h01 hmv hfin hv hgeo
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (factor_nonneg old (by linarith only [hp.1]) hξ)) hb.le)
  rw [rawCharge, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t h
  dsimp only [charge]
  rw [hlevel t (mem_Ioi.mp h).le, mul_div_cancel_left₀ _ hb.ne']

end JointEntropy.Hex
