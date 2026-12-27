import JointEntropy.LowDefs
import JointEntropy.PairDelta

/-! Directed cost variation on shrinking sections for d = 1/6. A
comparison of the true prefix fees suffices, even when either infimum
is not attained. -/
namespace JointEntropy.Low
open MeasureTheory Set
variable {A B : Set ℝ}

private theorem delete_fee_bound (A : Set ℝ) :
    0 ≤ fee A ∧ fee A ≤ Real.log 2 * volume.real A := by
  have hc : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨hl, hu⟩ := height_at_bounds (d := 1/6) (by norm_num) A
  exact ⟨mul_nonneg hc.le hl, by rw [fee, mul_comm]; exact (le_div_iff₀ hc).mp hu⟩

private theorem delete_cross_fee (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) :
    fee B - fee A ≤ (1/6) * (volume.real A - volume.real B) ∧
    fee A - fee B ≤ Real.log 2 * (volume.real A - volume.real B) := by
  -- Only d is used by delta_step.
  let π : Pairing.Plan := ⟨1/6, 0, 0, by norm_num, le_rfl, le_rfl⟩
  obtain ⟨a, ha, he⟩ := Pairing.delta_step π hB hA hf hsub
  change a ∈ Icc (-(1/6:ℝ)) (Real.log 2) at ha
  change fee A = fee B + a*(volume.real A - volume.real B) at he
  have h := sub_nonneg.mpr (measureReal_mono hsub hf)
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right ha.1 h]
  · linarith only [he, mul_le_mul_of_nonneg_right ha.2 h]

private theorem delete_cost_eq (A : Set ℝ) :
    verticalCost A = fee A / volume.real A - Real.log (volume.real A) :=
  verticalCost_eq A

/-- On a retained point the corrected negative logarithm can only increase.
The positive length of B is essential, whereas no upper bound on A is needed. -/
theorem delete_cross_mono (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) (hw : 0 < volume.real B) :
    verticalCost A ≤ verticalCost B := by
  have hle := measureReal_mono hsub hf
  have hl := hw.trans_le hle
  have hc := (delete_cross_fee hA hB hsub hf).2
  have hfee : fee A - fee B ≤ volume.real A - volume.real B :=
    hc.trans (mul_le_of_le_one_left (sub_nonneg.mpr hle) (by linarith only [Real.log_two_lt_d9]))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hw hl)
  rw [Real.log_div hw.ne' hl.ne', le_sub_iff_add_le, le_div_iff₀ hl] at hlog
  have hm := div_le_div_of_nonneg_left (delete_fee_bound B).1 hw hle
  rw [delete_cost_eq, delete_cost_eq]
  refine le_trans ?_ (sub_le_sub hm (le_refl _))
  suffices (fee A - fee B) / volume.real A ≤
      Real.log (volume.real A) - Real.log (volume.real B) by
    rw [sub_div] at this
    linarith only [this]
  rw [div_le_iff₀ hl]
  linarith only [hfee, hlog]

/-- The two bounds in lower-small §2 before (3), at the price 1/6.
The zero-length section is included without dividing by its length. -/
theorem delete_cross (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) (ha : volume.real A ≤ 1) :
    let l := volume.real A
    let w := volume.real B
    w * verticalCost B - l * verticalCost A ≤ (1+(1/6))*(l-w) ∧
    w * (verticalCost B - verticalCost A) ≤ 1.86*(l-w) := by
  intro l w
  have hle : w ≤ l := measureReal_mono hsub hf
  have hgap := sub_nonneg.mpr hle
  have hl₀ : 0 ≤ l := measureReal_nonneg
  have hlog₀ : Real.log l ≤ 0 := Real.log_nonpos hl₀ ha
  have hcA : verticalCost A = fee A / l - Real.log l := delete_cost_eq A
  have hcB : verticalCost B = fee B / w - Real.log w := delete_cost_eq B
  rcases (show 0 ≤ w from measureReal_nonneg).eq_or_lt with hw | hw
  · have hC : 0 ≤ verticalCost A := by
      rw [hcA]
      exact sub_nonneg.mpr (hlog₀.trans (div_nonneg (delete_fee_bound A).1 hl₀))
    rw [← hw, zero_mul, zero_mul]
    constructor <;> linarith only [hl₀, mul_nonneg hl₀ hC]
  have hl := hw.trans_le hle
  have hfee : fee B - fee A ≤ (1/6)*(l-w) :=
    (delete_cross_fee hA hB hsub hf).1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hl hw)
  rw [Real.log_div hl.ne' hw.ne', le_sub_iff_add_le, le_div_iff₀ hw] at hlog
  have hAeq : l * (fee A / l) = fee A := mul_div_cancel₀ _ hl.ne'
  have hBeq : w * (fee B / w) = fee B := mul_div_cancel₀ _ hw.ne'
  have hAhi : fee A / l ≤ 0.6932 :=
    ((div_le_iff₀ hl).mpr (delete_fee_bound A).2).trans (by linarith only [Real.log_two_lt_d9])
  rw [hcA, hcB]
  constructor
  · linarith only [hfee, hlog, hAeq, hBeq, mul_nonpos_of_nonneg_of_nonpos hgap hlog₀]
  · linarith only [hfee, hlog, hAeq, hBeq, hgap, mul_le_mul_of_nonneg_left hAhi hgap]

end JointEntropy.Low
