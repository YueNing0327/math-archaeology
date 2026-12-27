import JointEntropy.Rectangle
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The original problem on all of ℝⁿ. No normalization, face condition,
smooth boundary, moment condition or balance assumption on the table. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Fin n → Fin n → ℝ
variable {n : ℕ}

def Positive (a : Table n) : Prop := ∀ i j, 0 < a i j

def weight (a : Table n) (p : ℝ) (i : Fin n) (x : Point n) : ℝ :=
  (∑ j, a i j * |x j| ^ p) ^ (1/p)

def pairing {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) (φ : X → ℝ) : ℝ :=
  (∫ x, φ x ∂σ.toJordanDecomposition.posPart) - ∫ x, φ x ∂σ.toJordanDecomposition.negPart

/-- The finite signed measure σ represents Dᵢ 1_E. -/
def IsDerivative (E : Set (Point n)) (i : Fin n) (σ : SignedMeasure (Point n)) : Prop :=
  ∀ φ : Point n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    pairing σ φ = -(∫ x in E, fderiv ℝ φ x (Pi.single i 1))

/-- Finite-perimeter competitors with positive finite Lebesgue volume.
Membership does not depend on the table or the exponent. -/
structure Region (n : ℕ) where
  carrier : Set (Point n)
  measurable : NullMeasurableSet carrier volume
  positive : 0 < volume carrier
  finite : volume carrier < ∞
  derivative : Fin n → SignedMeasure (Point n)
  ibp : ∀ i, IsDerivative carrier i (derivative i)

/-- Infinite weighted perimeter is allowed; no conversion of ∞ to 0. -/
def perimeter (a : Table n) (p : ℝ) (E : Region n) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x, ENNReal.ofReal (weight a p i x) ∂(E.derivative i).totalVariation

def cost (a : Table n) (p : ℝ) (E : Region n) : ℝ≥0∞ :=
  perimeter a p E / volume E.carrier

def boxSet (l u : Point n) := {x : Point n | ∀ i, l i < x i ∧ x i < u i}

/-- Arbitrary translates, up to null sets. -/
def IsBox (B : Region n) : Prop :=
  ∃ l u : Point n, (∀ i, l i < u i) ∧ B.carrier =ᵐ[volume] boxSet l u

def BoxWins (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : Table n, Positive a → ∃ B : Region n, IsBox B ∧ ∀ E : Region n, cost a p B ≤ cost a p E

def Defeat (n : ℕ) (p : ℝ) : Prop :=
  ∃ a : Table n, Positive a ∧ ∃ E : Region n, ∀ B : Region n, IsBox B → cost a p E < cost a p B

def pStar (n : ℕ) : ℝ := sSup {p : ℝ | 1 ≤ p ∧ BoxWins n p}

/-- Target specification, NOT a theorem. The two greatest-element clauses
rule out empty or unbounded sets disguising themselves through real sSup. -/
def SharpIn (n : ℕ) : Prop :=
  IsGreatest {p | RectTest n p} (R n) ∧
  IsGreatest {p | 1 ≤ p ∧ BoxWins n p} (R n) ∧
  pStar n = R n ∧
  (∀ p : ℝ, 1 ≤ p → (BoxWins n p ↔ p ≤ R n)) ∧
  (∀ p : ℝ, R n < p → Defeat n p)

def AllDimensions : Prop := ∀ n : ℕ, 3 ≤ n → SharpIn n

theorem Defeat.not_boxWins {p : ℝ} (h : Defeat n p) : ¬ BoxWins n p := by
  obtain ⟨a, ha, E, hE⟩ := h
  intro hall
  obtain ⟨B, hb, hB⟩ := hall a ha
  exact (hE B hb).not_ge (hB E)

end Teichmuller
