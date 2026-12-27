import JointEntropy.LowDefs

/-! Pay only on the removed set. The cross cost of the retained part
is charged at incremental rate L-1, not L, after cancellation. -/
open MeasureTheory Set
namespace JointEntropy.Low

theorem frozen_split {L : ℝ} {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {F G W T T' P : X → ℝ} (hm : ν ≤ μ)
    (hf : Integrable F μ) (hg : Integrable G ν) (hw : Integrable W μ)
    (ht : Integrable T μ) (ht' : Integrable T' ν) (hp : Integrable P ν)
    (hrem : ∀ x, F x ≤ W x - T x)
    (hkeep : ∀ᵐ x ∂ν, F x - G x ≤ P x + L*(T' x - T x)) :
    (∫ x, F x ∂μ) - (∫ x, G x ∂ν) ≤
      (∫ x, W x ∂μ) - (∫ x, W x ∂ν) + (∫ x, P x ∂ν) +
      (L-1)*(∫ x, T' x - T x ∂ν) + ((∫ x, T' x ∂ν) - ∫ x, T x ∂μ) := by
  have hn : 0 ≤ᵐ[μ] (fun x => W x - T x - F x) :=
    .of_forall fun x => sub_nonneg.mpr (hrem x)
  have hd := integral_mono_measure hm hn ((hw.sub ht).sub hf)
  have hfv := hf.mono_measure hm
  have htv := ht.mono_measure hm
  have hwv := hw.mono_measure hm
  erw [integral_sub (hwv.sub htv) hfv, integral_sub (hw.sub ht) hf, integral_sub hwv htv,
    integral_sub hw ht] at hd
  have hs := integral_mono_ae (hfv.sub hg) (hp.add ((ht'.sub htv).const_mul L)) hkeep
  erw [integral_sub hfv hg, integral_add hp ((ht'.sub htv).const_mul L),
    integral_const_mul, integral_sub ht' htv] at hs
  rw [integral_sub ht' htv]
  linarith only [hd, hs]

end JointEntropy.Low
