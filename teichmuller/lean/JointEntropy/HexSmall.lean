import JointEntropy.HexShortAccount
import JointEntropy.HexDirect
import JointEntropy.HexEmpty

/-! The geometric reduction includes the split at v=0 and does not
assume a positive lower bound on the original section lengths. -/
open MeasureTheory Set
namespace JointEntropy.Hex
variable {p z b M R : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

private theorem settle {H A B v w D b O F G J : ℝ}
    (hh : 0 < H) (hu : H ≤ 1)
    (ho : O+F ≤ 1-A)
    (hd : A-B ≤ G+(1-H)/H*F+J)
    (hs : G+J ≤ (1-H)/H*O + w/H*v + D/H*b^2) :
    0 ≤ 1-A-H*(1-B)+D*b^2+w*v := by
  field_simp [hh] at hd hs
  linarith only [hd,hs,mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hu)]

theorem small_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : 1 < p) (hz : 0 < z) (he : Grid.Six.badWidth U I = b)
    (hen : 0 < b → Energy p z b) : 0 ≤ zeroBalance p z b U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ,hlen]⟩
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg,measureReal_le_one⟩
  rcases hb.1.eq_or_lt with h|h
  · subst b
    rw [← h]
    exact empty_plane hU hlen hS hUs hR hs hI hf hp hz h.symm
  have ho := original_le hU hlen hS hUs hR hs hI hf he
  have hd := direct_bound hU hlen hS hUs hR hs hI hf (g_nonneg hp hz) (hen h) ⟨h,hb.2⟩ he
  rw [integral_const_mul] at hd
  have hw := settlement hlen hR hs hI hf hp hz he
  obtain ⟨hh,hH⟩ := h₁_mem hp hz
  exact settle (v := ∫ y in U, height 0.157 (I y)) (D := D p z) (w := S p z)
    (b := b) hh hH ho hd hw

theorem small_tail_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : p ∈ Icc (7:ℝ) 8) (hz : z ∈ Ioc (0:ℝ) 0.75) :
    0 ≤ zeroBalance p z (Grid.Six.badWidth U I) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ,hlen]⟩
  exact small_plane hU hlen hS hUs hR hs hI hf (by linarith only [hp.1]) hz.1 rfl
    (fun hb => energy_tail hp hz ⟨hb,measureReal_le_one⟩)

end JointEntropy.Hex
