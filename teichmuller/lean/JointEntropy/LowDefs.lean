import JointEntropy.PairFinish
import JointEntropy.DecFinish

/-! A common analytic interface for the 1/6 displacement. No geometric
projection, no coefficient table and no critical exponent are fields. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Low

structure Tariff where
  F : ℝ
  B : ℝ → ℝ
  slope : ℝ → ℝ
  lower : 1 ≤ F
  upper : F ≤ 2
  cont : Continuous slope
  diff : ∀ x, HasDerivAt B (slope x) x
  zero : ∀ {x}, x ≤ 0 → B x = 0
  flat : ∀ {x}, x ≤ 0 → slope x = 0
  mono : Monotone slope
  bound : ∀ x, slope x ∈ Icc 0 (F-1)
  exp : ∀ x, B x ≤ (F-1)*(x-1+Real.exp (-x))

def price (P : Tariff) (u : ℝ) := 1+u+positivePrice P.F u-P.B (-u)
def offset (P : Tariff) (u : ℝ) := positiveSlope P.F u + P.slope (-u)
def areaPrice (P : Tariff) (D : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, price P (verticalCost (I z.1)-crossCost D I z) ∂sheet D I
def frozenPrice (P : Tariff) (D : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, price P (verticalCost (I z.1)-crossCost D (bottomRows I) z) ∂sheet D (bottomRows I)
def removedCost (P : Tariff) (A : Set ℝ) :=
  1 + verticalCost A + positivePrice P.F (verticalCost A)
def deleteBill (P : Tariff) (A : Set ℝ) :=
  let l := volume.real A
  let v := height (1/6) A
  v * removedCost P A + (l-v)*(P.F * prefixGap l v)
def planeBalance (P : Tariff) (p b h h₂ D s : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let v := fun y => height (1/6) (I y)
  1-areaPrice P U I-h*(1-areaPrice P U (firstRows I))+D*b^2-
    h₂*rawT2 b p (volume.restrict U) v+s*(∫ y in U, v y)

def rebate (P : Tariff) (T : ℝ) := max 0 (P.B T-(P.slope T)^2/2)
def Reserve (P : Tariff) : Prop :=
  ∀ (β ξ : ℝ), β ∈ Ioc (0:ℝ) 1 →
    ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β)) →
    (1+ξ)*P.slope (-Real.log β+ξ) ≤ β-1-Real.log β + rebate P (-Real.log β+ξ)

def LineTest (P : Tariff) (p : ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo 0 1 →
    (∫ s in Ioo (0:ℝ) 1, minFee A (1-s) s * tentDensity p s) ≤
      volume.real A * (verticalCost A + P.B (verticalCost A))

end JointEntropy.Low
