import JointEntropy.MinAxisDefs2
import JointEntropy.MinAxisTile

noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart Site Ramp
variable {m n : ℕ}

def reserved (x : ℝ) (I : Rows m) := ∑ i ∈ (poor I).toFinset, deposit x i
def served (x : ℝ) (J : Rows m) := ∑ j ∈ (poor J).toFinset, draw x j
def angles (p x : ℝ) (I : Rows m) := ∑ i, scaled p (I i) x
def used (x : ℝ) (I : Rows m) (R : Fin m → Fin m → ℝ) :=
  ∑ j, ∑ i, if j ∈ I i then
    R j i * ∫ y in segment j, width i (min x y) else 0
def Plane (p : ℝ) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ {x : ℝ} {I J : Rows m} {R : Fin m → Fin m → ℝ},
    x ∈ Ioc (0:ℝ) 1 →
    (∀ j y, y ∈ tile x j → backing x I J j y (R j)) →
    (1/(m:ℝ))*angles p x I + reserved x I ≤
      B (poor I) 1 + served x J + used x I R

def point (a : Cell n m) (j k : Fin n) (y z : Fin m) :=
  update (update a j y) k z
def plane (A : Set (Cell n m)) (a : Cell n m) (j k : Fin n) : Rows m :=
  fun z => line A j (update a k z)
def baseR (A : Set (Cell n m)) (a : Cell n m) (i j k : Fin n) (y z : Fin m) :=
  excess A i j k (point a j k y z)
end JointEntropy.Grid.MinAxis
