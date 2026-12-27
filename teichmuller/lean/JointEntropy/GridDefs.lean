import JointEntropy.MidIrregular
import JointEntropy.CompDefs
import Mathlib.Order.UpperLower.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Normal-direction test on equal grids. All lines are taken on the
original grid. full coordinates are used in the sum so that a function
of the other coordinates gets averaged over m copies of the same line. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

abbrev Cell (d m : ℕ) := Fin d → Fin m
abbrev Pt (d : ℕ) := Fin d → ℝ
variable {d m : ℕ}

def line (A : Set (Cell d m)) (k : Fin d) (x : Cell d m) : Set (Fin m) :=
  {i | update x k i ∈ A}

def shrink (k : Fin d) (a b : Fin m) (A : Set (Cell d m)) : Set (Cell d m) :=
  {x | x ∈ A ∧ (x k = a → update x k b ∈ A)}

def grow (k : Fin d) (a b : Fin m) (A : Set (Cell d m)) : Set (Cell d m) :=
  {x | x ∈ A ∨ (x k = b ∧ update x k a ∈ A)}

def weightSum (v : Cell d m → ℝ) (A : Set (Cell d m)) :=
  ∑ x, A.indicator v x

def charge (P : Set (Fin m) → ℝ) (k : Fin d) (A : Set (Cell d m)) :=
  ∑ x, P (line A k x)

def score (v : Cell d m → ℝ) (q : Fin d → ℝ) (P : Set (Fin m) → ℝ) (A : Set (Cell d m)) :=
  weightSum v A - ∑ k, q k * charge P k A

structure LineLaw (P : Set (Fin m) → ℝ) : Prop where
  submod : ∀ A B, P (A ∪ B) + P (A ∩ B) ≤ P A + P B
  adjacent : ∀ (A : Set (Fin m)) (a b : Fin m), a.val+1 = b.val → a ∈ A → b ∉ A →
    P (A \ {a}) + P (insert b A) ≤ 2*P A

def segment (i : Fin m) := Ioo ((i.val:ℝ)/m) (((i.val:ℝ)+1)/m)
def strip (A : Set (Fin m)) := ⋃ i ∈ A, segment i
def premium (p : ℝ) (A : Set (Fin m)) :=
  ∫ s in Ioo (0:ℝ) 1, minFee (strip A) (1-s) s * tentDensity p s

def frac (A : Set (Fin m)) : ℝ := (A.ncard:ℝ) / m
def box (x : Cell d m) := univ.pi (fun k => segment (x k))
def unit (d : ℕ) : Set (Pt d) := univ.pi (fun _ => Ioo 0 1)
def point (x : Cell d m) (u : Pt d) : Pt d := fun k => ((x k).val + u k) / m
def avg (x : Cell d m) (f : Pt d → ℝ) := ∫ u in unit d, f (point x u)

end JointEntropy.Grid

