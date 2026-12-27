import JointEntropy.NarrowDefs

/-! The paid multiplier A is distinct from the projection scale η. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Narrow
variable {d m : ℕ}

structure Split where
  α : ℝ
  η : ℝ
  A : ℝ
  ratio : α ∈ Icc 0 1
  scale : 0 < η
  pos : 0 < A

def R₂ (w : Split) (p z : ℝ) := (1+z^p/(w.η*w.A)^p)^(-midShortGamma p)
def H₂ (w : Split) (p z : ℝ) :=
  w.α*w.A*(1-R₂ w p z)/(midShortGamma p*midShortQ p z)
def S (w : Split) (p z : ℝ) := (w.α*w.A*R₂ w p z-midShortR p z)/midShortQ p z
def D₀ (w : Split) (p z : ℝ) :=
  (1-w.α)*(1+1/z^p)^midShortGamma p +
    w.α*((1+1/z^p)/(1+(w.η*w.A/z)^p))^midShortGamma p

def billOne (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Cell d m → ℝ) (P : Low.Tariff) :=
  gMean p c * blockVolume D f +
    ∑ k, (qMean p c k * projMass D k - qHat p c k * (projMass D k - lateral P D (subgraph f) k))

def billTwo (w : Split) (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  w.α*(w.η*w.A)*projected p (zoom p c (w.η*w.A)) E (fun x => v x/w.η) +
  (1-w.α)*(∑ k, zeroMarginal p c k * projMass E k)

def SheetTest (w : Split) (P : Low.Tariff) (p : ℝ) : Prop :=
  ∀ {U : Set ℝ} {I : ℝ → Set ℝ} {R L z : ℝ},
    MeasurableSet U → volume U = 1 → 0 ≤ L → U ⊆ Ioo 0 L →
    0 ≤ R → (∀ y, I y ⊆ Ioo 0 R) →
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1} → (range I).Finite → 0 < z →
    0 ≤ Low.planeBalance P p (badWidth U I) (midShortH p z) (H₂ w p z)
      (D₀ w p z) (S w p z) U I ∧
      Low.areaPrice P U I ≤ 1+(badWidth U I)^2

end JointEntropy.Grid.Narrow
