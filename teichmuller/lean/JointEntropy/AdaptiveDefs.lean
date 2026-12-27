import JointEntropy.NarrowMerge

/-! One physical integrand. The choice η=0 represents the limiting
infinite cutoff (self coordinate only); in that case R₂=1 by div_zero. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.Adaptive
variable {d m : ℕ}

structure Plan where
  α : ℝ
  A : ℝ
  ratio : α ∈ Icc 0 1
  pos : 0 < A

def R₂ (w : Plan) (η p z : ℝ) := (1+z^p/(η*w.A)^p)^(-midShortGamma p)
def H₂ (w : Plan) (η p z : ℝ) :=
  w.α*w.A*(1-R₂ w η p z)/(midShortGamma p*midShortQ p z)
def S (w : Plan) (η p z : ℝ) := (w.α*w.A*R₂ w η p z-midShortR p z)/midShortQ p z
def D₀ (w : Plan) (η p z : ℝ) :=
  (1-w.α)*(1+1/z^p)^midShortGamma p +
    (if η = 0 then 0 else w.α*((1+1/z^p)/(1+(η*w.A/z)^p))^midShortGamma p)

def SheetTest (w : Plan) (P : Low.Tariff) (p : ℝ) : Prop :=
  ∀ {U : Set ℝ} {I : ℝ → Set ℝ} {R L z : ℝ},
    MeasurableSet U → volume U = 1 → 0 ≤ L → U ⊆ Ioo 0 L →
    0 ≤ R → (∀ y, I y ⊆ Ioo 0 R) →
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1} → (range I).Finite → 0 < z →
    (∃ η : ℝ, 0 ≤ η ∧ 0 ≤ Low.planeBalance P p (Narrow.badWidth U I) (midShortH p z) (H₂ w η p z)
      (D₀ w η p z) (S w η p z) U I) ∧
      Low.areaPrice P U I ≤ 1+(Narrow.badWidth U I)^2


def width (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) (t : ℝ) :=
  frac (line (pool E v t) k x)
def depth (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :=
  ∫ t in Ioi (0:ℝ), frac (line (onTop E v t) k x)
def income (p Z : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :=
  ∫ t in Ioi (0:ℝ), width E v k x t * shade p Z (width E v k x t/t)
def collected (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :=
  ∫ u in unit d, coeff p c u k * income p (powerSum p c u) E v k x

end JointEntropy.Grid.Adaptive
