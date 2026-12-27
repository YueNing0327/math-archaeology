import JointEntropy.HexSmall
import JointEntropy.HexReduction
import JointEntropy.RefinedProjection

/-! Isolate the two remaining budgets. The range 0 < z ≤ 3/4,
every zero bad-width case and the separate projection bound require
neither hypothesis. -/
open Set MeasureTheory
namespace JointEntropy.Hex
open Grid.Refined (Fits plan capAt)
variable {p z b M R : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

def Chargeable (p z : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) : Prop :=
  ∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt plan η p z) K ∧
    0 ≤ Grid.Refined.planeBalance plan η p z K U I

def ShortWindow (p : ℝ) : Prop :=
  ∀ {z b : ℝ}, z ∈ Ioc (0.75:ℝ) 2.78 → b ∈ Ioc (0:ℝ) 1 → Energy p z b

def HighWindow (p : ℝ) : Prop :=
  ∀ {U : Set ℝ} {I : ℝ → Set ℝ} {R M z : ℝ},
    MeasurableSet U → volume U = 1 → 0 ≤ M → U ⊆ Ioo 0 M →
    0 ≤ R → (∀ y, I y ⊆ Ioo 0 R) →
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1} → (range I).Finite →
    0 < Grid.Six.badWidth U I → 2.78 ≤ z → Chargeable p z U I

theorem chargeable_tiny
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : p ∈ Icc (7:ℝ) 8) (hz : z ∈ Ioc (0:ℝ) 0.75) : Chargeable p z U I :=
  zero_scale (by linarith only [hp.1]) hz.1 rfl
    (small_tail_plane hU hlen hS hUs hR hs hI hf hp hz)

theorem sheet_of_windows (hp : p ∈ Icc (7:ℝ) 8) (ha : ShortWindow p) (hb : HighWindow p) :
    Grid.Refined.SheetTest plan p := by
  intro U I R M z hU hlen hS hUs hR hs hI hf hz
  have hp' : 1 < p := by linarith only [hp.1]
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have h : ∀ t : ℝ, 0 < t → Chargeable p t U I := by
    intro t ht
    rcases (show 0 ≤ Grid.Six.badWidth U I from measureReal_nonneg).eq_or_lt with he|he
    · exact zero_scale hp' ht he.symm (empty_plane hU hlen hS hUs hR hs hI hf hp' ht he.symm)
    rcases le_total 2.78 t with hl|hl
    · exact hb hU hlen hS hUs hR hs hI hf he hl
    rcases le_or_gt t 0.75 with hu|hu
    · exact chargeable_tiny hU hlen hS hUs hR hs hI hf hp ⟨ht,hu⟩
    exact zero_scale hp' ht rfl (small_plane hU hlen hS hUs hR hs hI hf hp' ht rfl
      (fun _ => ha ⟨hu,hl⟩ ⟨he,measureReal_le_one⟩))
  exact ⟨h z hz,Grid.Refined.projection (w := plan) hp' hlen h⟩

end JointEntropy.Hex

namespace Teichmuller
open JointEntropy

theorem sharp_six_of_windows (ha : Hex.ShortWindow (R 6)) (hb : Hex.HighWindow (R 6)) :
    SharpIn 6 :=
  sharp_six_of_sheets (Hex.sheet_of_windows
    ⟨by linarith only [six_range.1],by linarith only [six_range.2]⟩ ha hb)

end Teichmuller
