import JointEntropy.BoxFaces
import JointEntropy.BoxFTC
import Mathlib.MeasureTheory.Integral.Prod

/-! An open Cartesian box as a finite-perimeter competitor. Fubini and
the fundamental theorem give its derivative, in mutually singular parts. -/

noncomputable section
open MeasureTheory Function Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ}

/-- Split out coordinate i, leaving the product of the other factors. -/
private theorem integral_split_axis (μ : Fin (n+1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (i : Fin (n+1))
    {φ : Point (n+1) → ℝ} (hi : Integrable φ (Measure.pi μ)) :
    let base := Measure.pi fun j => μ (i.succAbove j)
    Integrable (fun x : Point n => ∫ t, φ (i.insertNth t x) ∂μ i) base ∧
    (∫ y, φ y ∂Measure.pi μ) = ∫ x : Point n, ∫ t, φ (i.insertNth t x) ∂μ i ∂base := by
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) μ i).symm _
  have hs := hmp.integrable_comp_of_integrable hi
  exact ⟨hs.integral_prod_right, (hmp.integral_comp' φ).symm.trans (integral_prod_symm _ hs)⟩

/-- Integrating on a face is integrating over the remaining open sides. -/
theorem boxFace_integral {l u : Point (n+1)} (i : Fin (n+1)) (t : ℝ)
    {φ : Point (n+1) → ℝ} (hi : Integrable φ (boxFace l u i t)) :
    let base := Measure.pi fun j => side l u (i.succAbove j)
    Integrable (fun x : Point n => φ (i.insertNth t x)) base ∧
    (∫ y, φ y ∂boxFace l u i t) = ∫ x : Point n, φ (i.insertNth t x) ∂base := by
  have h := integral_split_axis (update (side l u) i (Measure.dirac t)) i hi
  have hu : (fun j => update (side l u) i (Measure.dirac t) (i.succAbove j)) =
      (fun j => side l u (i.succAbove j)) := funext fun j => update_of_ne (i.succAbove_ne j) _ _
  simp only [hu, update_self, integral_dirac] at h
  exact h

theorem box_integral_fderiv {l u : Point n} (i : Fin n) (h : l i < u i)
    {φ : Point n → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x in boxSet l u, fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ x ∂boxFace l u i (u i)) - ∫ x, φ x ∂boxFace l u i (l i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hi : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) (Measure.pi (side l u)) := by
      apply ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      exact (hs.fderiv ℝ).comp_left (g := fun f : Point (n+1) →L[ℝ] ℝ => f (Pi.single i 1)) rfl
    have hface (t : ℝ) : Integrable φ (boxFace l u i t) :=
      hφ.continuous.integrable_of_hasCompactSupport hs
    obtain ⟨h₁, hu⟩ := boxFace_integral i (u i) (hface _)
    obtain ⟨h₂, hl⟩ := boxFace_integral i (l i) (hface _)
    rw [boxSet_restrict, (integral_split_axis _ i hi).2, hu, hl, ← integral_sub h₁ h₂]
    exact integral_congr_ae (.of_forall fun x => integral_insert_deriv hφ i x h.le)

/-- Dᵢ 1_box is lower face minus upper face. The supports are disjoint,
so no mass is cancelled in passing to the total variation. -/
def boxJordan {l u : Point n} (h : ∀ i, l i < u i) (i : Fin n) :
    JordanDecomposition (Point n) :=
  ⟨boxFace l u i (l i), boxFace l u i (u i), boxFace_mutuallySingular i (h i)⟩

theorem box_ibp {l u : Point n} (h : ∀ i, l i < u i) (i : Fin n) :
    IsDerivative (boxSet l u) i (boxJordan h i).toSignedMeasure := by
  intro φ hφ hs
  rw [pairing, JordanDecomposition.toJordanDecomposition_toSignedMeasure,
    box_integral_fderiv i (h i) hφ hs, neg_sub]
  rfl

/-- Axis-parallel open boxes, with arbitrary translation and strictly
positive side lengths. -/
def boxRegion (l u : Point n) (h : ∀ i, l i < u i) : Region n where
  carrier := boxSet l u
  measurable := (boxSet_measurable l u).nullMeasurableSet
  positive := by
    rw [boxSet_volume]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (h i)))
  finite := by
    rw [boxSet_volume]
    exact (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top).lt_top
  derivative i := (boxJordan h i).toSignedMeasure
  ibp := box_ibp h

variable {l u : Point n}

@[simp] theorem boxRegion_carrier (h : ∀ i, l i < u i) :
    (boxRegion l u h).carrier = boxSet l u := rfl

theorem boxRegion_isBox (h : ∀ i, l i < u i) : IsBox (boxRegion l u h) :=
  ⟨l, u, h, by rw [boxRegion_carrier]⟩

theorem boxRegion_volume (h : ∀ i, l i < u i) :
    volume (boxRegion l u h).carrier = ∏ i, ENNReal.ofReal (u i - l i) :=
  boxSet_volume l u

theorem boxRegion_totalVariation (h : ∀ i, l i < u i) (i : Fin n) :
    ((boxRegion l u h).derivative i).totalVariation =
      boxFace l u i (l i) + boxFace l u i (u i) := by
  change (boxJordan h i).toSignedMeasure.totalVariation = _
  rw [SignedMeasure.totalVariation, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  rfl

theorem boxRegion_totalVariation_univ (h : ∀ i, l i < u i) (i : Fin n) :
    ((boxRegion l u h).derivative i).totalVariation univ =
      2 * ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (u j - l j) := by
  rw [boxRegion_totalVariation, add_apply, boxFace_univ, boxFace_univ, two_mul]

/-- The exact weighted area of all faces; no finiteness-to-real coercion. -/
theorem boxRegion_perimeter (h : ∀ i, l i < u i) (a : Table n) (p : ℝ) :
    perimeter a p (boxRegion l u h) =
      ∑ i, ((∫⁻ x, ENNReal.ofReal (weight a p i x) ∂boxFace l u i (l i)) +
        (∫⁻ x, ENNReal.ofReal (weight a p i x) ∂boxFace l u i (u i))) := by
  simp only [perimeter, boxRegion_totalVariation, lintegral_add_measure]

end Teichmuller

