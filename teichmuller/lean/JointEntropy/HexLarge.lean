import JointEntropy.HexLargeEntropy
import JointEntropy.HexLargeOriginal
import JointEntropy.HexLargeFirst
import JointEntropy.HexLargeRows
import JointEntropy.HexBudgetDefs
import JointEntropy.HexWindows

/-! Pay the entropy and column variance from the same original sheet.
All terms are taken at the same scale and the same bad-row fraction. -/
open Set MeasureTheory
namespace JointEntropy.Hex
open Grid.Refined (capAt plan lossRate rawCharge)
variable {U : Set ℝ} {I : ℝ → Set ℝ} {p z b R M : ℝ}

private theorem scale_reward (w a m : ℝ) (u : ℝ → ℝ) (R : ℝ) :
    (∫ x in Ioo 0 R, reward (w*a) (w*m) (u x)) =
      w * (∫ x in Ioo 0 R, reward a m (u x)) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold reward
  ring

set_option maxHeartbeats 800000 in
theorem chargeable_of_large
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hz : 0 < z) (he : Grid.Six.badWidth U I = b)
    (hl : Large p z b) : Chargeable p z U I := by
  obtain ⟨η,old,Q,C,d,m,P,J,e,g,md,mg,hη,ht,hQ,hm,ha,hc⟩ := hl
  let ν := (volume : Measure ℝ).restrict U
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ,hlen]⟩
  have hξ := cap_nonneg (p := p) hη hz
  refine ⟨η,_,hη,charge_fits ht hp hm hξ hQ,?_⟩
  have hpay := charge_bound ht hp hm hξ hR hs hI hf he hc.hb.1
  have halloc := large_entropy hU hlen hS hUs hR hs hI hf he ha
  have horig := large_original hU hlen hS hUs hR hs hI hf he hc.hb hc.hm
  have hfirst := large_first hU hlen hS hUs hR hs hI hf
  let l := fun y => volume.real (I y)
  let v := fun y => height 0.157 (I y)
  have hl : Measurable l := (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hv : Measurable v := (original_row_data hR hs hI he).1
  have hfl : (range l).Finite := (hf.image (fun A => volume.real A)).subset
    (by rintro _ ⟨y,rfl⟩; exact ⟨_,mem_range_self y,rfl⟩)
  have hfv : (range v).Finite := (hf.image (height 0.157)).subset
    (by rintro _ ⟨y,rfl⟩; exact ⟨_,mem_range_self y,rfl⟩)
  have hvl (y) : v y ∈ Icc (0:ℝ) (l y/2) := by
    obtain ⟨h₀,h₁⟩ := height_bounds (I y)
    have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨h₀,h₁.trans_eq ?_⟩
    unfold l
    field_simp
  have hr := budget_rows (ν := ν) hc hl hv hfl hfv hvl he
  dsimp only [Grid.Refined.planeBalance,wideD,wideS,firstHeightAt,ν,v,l] at hr halloc hfirst hpay ⊢
  rw [he]
  rw [scale_reward] at halloc
  unfold weight room at halloc
  linarith only [hr,halloc,horig,mul_le_mul_of_nonneg_left hfirst hc.hh,
    mul_le_mul_of_nonneg_left hpay (loss_rate_nonneg (p := p) hz)]

end JointEntropy.Hex
