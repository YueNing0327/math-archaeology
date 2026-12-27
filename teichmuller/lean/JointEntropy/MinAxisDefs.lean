import JointEntropy.SitePlane
import JointEntropy.QuartFirstPremium
import JointEntropy.SiteRated

/-! A cross-section at physical x>0. Each other open cell has width
1/(m x) in the normalized slice. Upper ranks are constant on an
occupied cell; this permits the eventual sector sum on the real cube
without a discretization error at coinciding cell indices. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Ramp Site
variable {m n : ℕ}

def rank (X : Set (Fin m)) (i : Fin m) := edgeTop i + frac (X ∩ Ioi i)
def bad (X : Set (Fin m)) := 0 < height 0.173 (strip X)
def nz (X : Set (Fin m)) := 0 < frac X
def tile (x : ℝ) (i : Fin m) := dilation x⁻¹ (segment i)
def stretch (x : ℝ) (X : Set (Fin m)) := dilation x⁻¹ (strip X)
def wid (m : ℕ) (x : ℝ) := (1/(m:ℝ))/x
def nlen (x : ℝ) (X : Set (Fin m)) := frac X / x

def lineAt (A : Set (Cell n m)) (i : Fin n) (a : Cell n m) := line A i a
def rangeAt (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  {s | nz (line A i (Function.update a j s))}
def gapsAt (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  {s | bad (line A i (Function.update a j s))}
def gain (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  rank (rangeAt A i j a) (a j) / frac (line A i a)
def excess (A : Set (Cell n m)) (i j k : Fin n) (a : Cell n m) :=
  gain A i j a + gain A j k a + gain A k i a - 3

def sector (i j k : Fin m) :=
  ∫ x in segment i, ∫ y in segment j, width k (min x y)

def draw (x : ℝ) (j : Fin m) :=
  ∫ y in segment j, if y < x then x-0.71*y else 0
def deposit (x : ℝ) (k : Fin m) :=
  ∫ z in segment k, if x ≤ z then z-0.71*x else 0

end JointEntropy.Grid.MinAxis
