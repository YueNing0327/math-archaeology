import JointEntropy.SiteEdgeDefs
import JointEntropy.QuartPlaneDefs
import JointEntropy.SiteScale
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp Quart

variable {m : ℕ}
def moneyAngle (p : ℝ) (I : Rows m) :=
  ∑ x, ∫ u in segment x, scaled p (col I x) u
def shadow (I : Rows m) := ∑ x, ∫ u in segment x, len (col I x) u
def moment (X : Set (Fin m)) := ∫ v in strip X, v
def sheetArea (I : Rows m) := (∑ y, frac (I y))/(m:ℝ)
end JointEntropy.Grid.Site
