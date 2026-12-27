import JointEntropy.HexIrregular
import JointEntropy.HexTerminal
import JointEntropy.SeptFinish

noncomputable section
open Set MeasureTheory Teichmuller
namespace JointEntropy.Hex

def verticalCost (A : Set ℝ) := -Real.log (correctedLengthAt 0.157 A)
def crossCost (D : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) := verticalCost (transverse D I z.2)
def price (u : ℝ) := 1+u+positivePrice 2.0472 u-sixNegative (-u)
def offset (u : ℝ) := positiveSlope 2.0472 u + sixNegativeSlope (-u)
def areaPrice (D : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, price (verticalCost (I z.1)-crossCost D I z) ∂sheet D I
def LineTest (p : ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo 0 1 →
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      volume.real A * (verticalCost A + sixNegative (verticalCost A))

theorem height_bounds (A : Set ℝ) :
    0 ≤ height 0.157 A ∧ height 0.157 A ≤ Real.log 2 * volume.real A / (2 * Real.log 2) := by
  have hd0 : (0:ℝ) ≤ 0.157 := by norm_num
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cost (s : Ici (0:ℝ)) := pairFeeAt 0.157 A (Ioo 0 s.val)
  have hn (s : Ici (0:ℝ)) : 0 ≤ cost s :=
    add_nonneg (mul_nonneg hc.le measureReal_nonneg) (mul_nonneg hd0 measureReal_nonneg)
  have hlo : BddBelow (range cost) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hn s⟩
  refine ⟨div_nonneg (le_ciInf hn) (by positivity), div_le_div_of_nonneg_right ?_ (by positivity)⟩
  exact (ciInf_le hlo ⟨0, mem_Ici.mpr le_rfl⟩).trans_eq (by simp [cost, pairFeeAt])

theorem verticalCost_eq (A : Set ℝ) :
    verticalCost A = 2 * Real.log 2 * height 0.157 A / volume.real A - Real.log (volume.real A) := by
  unfold verticalCost correctedLengthAt
  by_cases hz : volume.real A = 0
  · simp [hz]
  rw [Real.log_mul hz (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem corrected_section (A : Set ℝ) :
    volume.real A * (-Real.log (correctedLengthAt 0.157 A)) =
      H (volume.real A) + 2 * Real.log 2 * height 0.157 A := by
  by_cases ha : volume.real A = 0
  · obtain ⟨hl, hu⟩ := height_bounds A
    have hz : height 0.157 A = 0 := le_antisymm (by simpa [ha] using hu) hl
    rw [ha, hz]; simp
  · rw [correctedLengthAt, Real.log_mul ha (Real.exp_pos _).ne', Real.log_exp]
    unfold H Real.negMulLog
    field_simp
    ring


theorem line_test {p : ℝ} (hp : p ∈ Ioc (1:ℝ) (R 6)) : LineTest p := by
  intro A hA hs
  have h := irregular hp.1 (fun v hv => terminal ⟨hp.1.le,hp.2⟩ hv) hA hs
  rw [minFee_eq_height_of_nonneg hs (by norm_num : (0:ℝ) ≤ 0.157)] at h
  exact h

end JointEntropy.Hex
