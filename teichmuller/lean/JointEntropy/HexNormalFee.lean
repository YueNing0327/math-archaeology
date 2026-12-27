import JointEntropy.HexDefs
import JointEntropy.PairDelta
import JointEntropy.CompLimit

/-!
The original 0.157 fee is continuous under a.e. stabilization of bounded
sections. Only the displacement field of the pairing plan enters here.
The two directed differences vanish separately.
-/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Six
variable {A : ℕ → Set ℝ} {B U : Set ℝ}

private theorem fee_diff {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : volume A ≠ ⊤) (hb : volume B ≠ ⊤) :
    feeAt 0.157 A - feeAt 0.157 B ≤ Real.log 2 * volume.real (A \ B) + (0.157:ℝ)*volume.real (B \ A) :=
  Pairing.delta_diff ⟨0.157, 0, 0, by norm_num, le_rfl, le_rfl⟩ hA hB ha hb

theorem fee_limit (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hbs : B ⊆ U)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => feeAt 0.157 (A n)) atTop (𝓝 (feeAt 0.157 B)) := by
  have h₁ : Tendsto (fun n => volume.real (A n \ B)) atTop (𝓝 0) := by
    rw [← measureReal_empty (μ := (volume : Measure ℝ))]
    refine Comp.section_length_limit hU hf (fun n => (hm n).diff hb)
      (fun n => sdiff_subset.trans (hs n)) MeasurableSet.empty ?_
    filter_upwards [hc] with y hy
    filter_upwards [hy] with n hn
    simp [hn]
  have h₂ : Tendsto (fun n => volume.real (B \ A n)) atTop (𝓝 0) := by
    rw [← measureReal_empty (μ := (volume : Measure ℝ))]
    refine Comp.section_length_limit hU hf (fun n => hb.diff (hm n))
      (fun _ => sdiff_subset.trans hbs) MeasurableSet.empty ?_
    filter_upwards [hc] with y hy
    filter_upwards [hy] with n hn
    simp [hn]
  have hfa (n : ℕ) := measure_ne_top_of_subset (hs n) hf
  have hfb := measure_ne_top_of_subset hbs hf
  have hlo := (tendsto_const_nhds (x := feeAt 0.157 B)).sub
    ((h₂.const_mul (Real.log 2)).add (h₁.const_mul (0.157)))
  have hhi := (tendsto_const_nhds (x := feeAt 0.157 B)).add
    ((h₁.const_mul (Real.log 2)).add (h₂.const_mul (0.157)))
  simp only [mul_zero, add_zero, sub_zero] at hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => by linarith only [fee_diff hb (hm n) hfb (hfa n)])
    (fun n => by linarith only [fee_diff (hm n) hb (hfa n) hfb])

/-- Continuity is needed only at nonzero limiting lengths. -/
theorem vertical_limit (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hbs : B ⊆ U)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B)
    (h0 : volume.real B ≠ 0) :
    Tendsto (fun n => Hex.verticalCost (A n)) atTop (𝓝 (Hex.verticalCost B)) := by
  have hl := Comp.section_length_limit hU hf hm hs hb hc
  simp_rw [Hex.verticalCost_eq]
  exact ((fee_limit hU hf hm hs hb hbs hc).div hl h0).sub (hl.log h0)

end JointEntropy.Grid.Six
