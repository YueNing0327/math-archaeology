import JointEntropy.Weights
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ}

/-- Two finite measures representing a signed measure need not be mutually
singular. Their common part cancels in the pairing. -/
theorem pairing_of_sub {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {σ : SignedMeasure α} {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : σ = μ.toSignedMeasure - ν.toSignedMeasure)
    {φ : α → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    pairing σ φ = (∫ x, φ x ∂μ) - ∫ x, φ x ∂ν := by
  have h := (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).trans heq
  rw [JordanDecomposition.toSignedMeasure, sub_eq_sub_iff_add_eq_add,
    ← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add,
    Measure.toSignedMeasure_eq_toSignedMeasure_iff] at h
  have hi (m : Measure α) [IsFiniteMeasure m] : Integrable φ m :=
    hφ.integrable_of_hasCompactSupport hs
  rw [pairing, sub_eq_sub_iff_add_eq_add,
    ← integral_add_measure (hi _) (hi _), ← integral_add_measure (hi _) (hi _), h]

private theorem add_signed_eq_sub {α : Type*} [MeasurableSpace α] (σ τ : SignedMeasure α) :
    σ + τ =
      (σ.toJordanDecomposition.posPart + τ.toJordanDecomposition.posPart).toSignedMeasure -
      (σ.toJordanDecomposition.negPart + τ.toJordanDecomposition.negPart).toSignedMeasure := by
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_sub_add_comm]
  exact congrArg₂ (· + ·) σ.toSignedMeasure_toJordanDecomposition.symm
    τ.toSignedMeasure_toJordanDecomposition.symm

theorem pairing_add (σ τ : SignedMeasure (Point n)) {φ : Point n → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    pairing (σ+τ) φ = pairing σ φ + pairing τ φ := by
  have hi (m : Measure (Point n)) [IsFiniteMeasure m] : Integrable φ m :=
    hφ.integrable_of_hasCompactSupport hs
  rw [pairing_of_sub (add_signed_eq_sub σ τ) hφ hs,
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
    add_sub_add_comm]
  rfl

theorem variation_sub_le {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation ≤ μ + ν := by
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem variation_add_le (σ τ : SignedMeasure (Point n)) :
    (σ+τ).totalVariation ≤ σ.totalVariation + τ.totalVariation := by
  rw [add_signed_eq_sub σ τ]
  refine (variation_sub_le _ _).trans_eq ?_
  unfold SignedMeasure.totalVariation
  exact add_add_add_comm _ _ _ _

/-- The derivative of the union is the signed sum: touching faces may cancel. -/
def disjointRegion (E F : Region n) (hd : Disjoint E.carrier F.carrier) : Region n where
  carrier := E.carrier ∪ F.carrier
  measurable := E.measurable.union F.measurable
  positive := E.positive.trans_le (measure_mono subset_union_left)
  finite := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨E.finite, F.finite⟩)
  derivative i := E.derivative i + F.derivative i
  ibp i φ hφ hs := by
    have hsp : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
      (hs.fderiv ℝ).comp_left (g := fun A : Point n →L[ℝ] ℝ => A (Pi.single i 1)) rfl
    have hi : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) volume :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsp
    rw [pairing_add _ _ hφ.continuous hs, E.ibp i φ hφ hs, F.ibp i φ hφ hs,
      setIntegral_union₀ hd.aedisjoint F.measurable hi.integrableOn hi.integrableOn, neg_add]

theorem disjointRegion_volume {E F : Region n} (hd : Disjoint E.carrier F.carrier) :
    volume (disjointRegion E F hd).carrier = volume E.carrier + volume F.carrier :=
  measure_union₀ F.measurable hd.aedisjoint

theorem disjointRegion_finiteMoment {E F : Region n} (hd : Disjoint E.carrier F.carrier)
    (he : E.FiniteMoment) (hf : F.FiniteMoment) : (disjointRegion E F hd).FiniteMoment :=
  fun i => ((he i).add_measure (hf i)).mono_measure (variation_add_le (E.derivative i) (F.derivative i))

end Teichmuller
