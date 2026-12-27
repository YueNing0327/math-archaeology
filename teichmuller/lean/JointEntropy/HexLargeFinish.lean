import JointEntropy.HexHigh
import JointEntropy.HexLarge
import JointEntropy.HexLargeTail

open Set
namespace JointEntropy.Hex

theorem large {p z b : ℝ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hz : 2.78 ≤ z) (hb : b ∈ Ioc (0:ℝ) 1) : Large p z b := by
  rcases le_total z 20 with hu|hu
  · exact bounded_high hp ⟨hz,hu⟩ hb
  · exact tall_tail hp hu hb

theorem high_window {p : ℝ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : HighWindow p := by
  intro U I R M z hU hlen hS hUs hR hs hI hf hb hz
  have hprob : MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict U) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ,hlen]⟩
  exact chargeable_of_large hU hlen hS hUs hR hs hI hf hp (by linarith only [hz]) rfl
    (large hp hz ⟨hb,MeasureTheory.measureReal_le_one⟩)

end JointEntropy.Hex

namespace Teichmuller

theorem sharp_six_of_short (ha : JointEntropy.Hex.ShortWindow (R 6)) : SharpIn 6 :=
  sharp_six_of_windows ha (JointEntropy.Hex.high_window six_range)

end Teichmuller
