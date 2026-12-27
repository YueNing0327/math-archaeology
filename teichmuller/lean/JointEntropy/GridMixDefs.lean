import JointEntropy.GridDefs

noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ}

def DR (f : Pt d → ℝ) : Prop :=
  ∀ (k : Fin d) {x y : Pt d}, x ∈ Icc 0 1 → y ∈ Icc 0 1 → x ≤ y →
    ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      f (update y k t) + f (update x k s) ≤ f (update y k s) + f (update x k t)

def mixedPt (E : Set (Cell d m)) (J : Finset (Fin d)) (x : Cell d m) (u : Pt d) : Pt d :=
  fun k => if k ∈ J then u k * frac (line E k x) else point x u k

def mixedSum (E : Set (Cell d m)) (f : Pt d → ℝ) (J : Finset (Fin d)) (u : Pt d) :=
  ∑ x, E.indicator (fun y => f (mixedPt E J y u)) x

def sample (E : Set (Cell d m)) (J : Finset (Fin d)) (x : Cell d m) (u : Pt d)
    (k : Fin d) (i : Fin m) : Pt d := mixedPt E J (update x k i) u

end JointEntropy.Grid

