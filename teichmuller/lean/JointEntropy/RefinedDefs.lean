import JointEntropy.HexGridTest
import JointEntropy.AdaptiveMerge

/-! The majorant may vary with the cube point and line. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Refined
open JointEntropy.Grid.Adaptive (Plan D₀ S)
variable {d m : ℕ}

def Fits (p ξ : ℝ) (K : ℝ → ℝ) : Prop :=
  Continuous K ∧ K 0 = 0 ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) ξ,
    (1-u)*(disc p (y*(1-u)^p)-disc p y) ≤ K u

def lossRate (w : Plan) (p z : ℝ) := w.α*w.A/midShortQ p z
def capAt (w : Plan) (η p z : ℝ) := z^p/(η*w.A)^p

def gridCharge (K : ℝ → ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :=
  let b := frac (line E k x)
  ∫ t in Ioi (0:ℝ), b*K (frac (line (onTop E v t) k x)/b)

def rawCharge (K : ℝ → ℝ) (b : ℝ) (δ : Measure ℝ) (v : ℝ → ℝ) :=
  ∫ t in Ioi (0:ℝ), b*K (level δ v t/b)

def planeBalance (w : Plan) (η p z : ℝ) (K : ℝ → ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let b := Six.badWidth U I
  let v := fun y => height 0.157 (I y)
  1-Hex.areaPrice U I - midShortH p z*(1-Hex.areaPrice U (firstRowsAt 0.157 I)) +
    D₀ w η p z*b^2 - lossRate w p z*rawCharge K b (volume.restrict U) v +
    S w η p z*(∫ y in U, v y)

def SheetTest (w : Plan) (p : ℝ) : Prop :=
  ∀ {U : Set ℝ} {I : ℝ → Set ℝ} {R L z : ℝ},
    MeasurableSet U → volume U = 1 → 0 ≤ L → U ⊆ Ioo 0 L →
    0 ≤ R → (∀ y, I y ⊆ Ioo 0 R) →
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1} → (range I).Finite → 0 < z →
    (∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt w η p z) K ∧
      0 ≤ planeBalance w η p z K U I) ∧
      Hex.areaPrice U I ≤ 1+(Six.badWidth U I)^2

def plan : Plan := ⟨0.65,11.70,by norm_num,by norm_num⟩

end JointEntropy.Grid.Refined
