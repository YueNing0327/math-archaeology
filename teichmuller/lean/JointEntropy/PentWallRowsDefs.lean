import JointEntropy.PentWall
import JointEntropy.PentProjectionLedger
import JointEntropy.PentCut
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Five Teichmuller
open PentProjection (primary secondary M C X primary_side secondary_side charge_side charge_nonneg)
variable {m : ℕ} {a : Table 5} {p U K : ℝ} {r : Pt 4}
def flow (a : Table 5) (p : ℝ) (k : Fin 5) (r : Pt 4) : Flow
  | some i, some j => r i * marginal a p (axis k i) (axis k j)
  | _, _ => 0
def reserve (p : ℝ) (A : Set (Cell 4 m)) :=
  ∑ i, ∑ j, |primary A i j + secondary A i j - PentProjection.charge p A i j - Quart.V A|
def projection (p : ℝ) (A : Set (Cell 4 m)) (e : Order4) :=
  Projection ((∑ i, M A e i) - 4*Quart.V A) (C A e) (X p A e)
def next (e : Order4) (i : Fin 4) : Fin 3 :=
  (Fin.exists_succAbove_eq (e.injective.ne (show i+1 ≠ i by fin_cases i <;> decide))).choose
def skip (e : Order4) (i : Fin 4) : Fin 3 :=
  (Fin.exists_succAbove_eq (e.injective.ne (show i+2 ≠ i by fin_cases i <;> decide))).choose
theorem next_eq (e : Order4) (i : Fin 4) : (e i).succAbove (next e i) = e (i+1) :=
  (Fin.exists_succAbove_eq (e.injective.ne (show i+1 ≠ i by fin_cases i <;> decide))).choose_spec
theorem skip_eq (e : Order4) (i : Fin 4) : (e i).succAbove (skip e i) = e (i+2) :=
  (Fin.exists_succAbove_eq (e.injective.ne (show i+2 ≠ i by fin_cases i <;> decide))).choose_spec
theorem distinct (e : Order4) (i : Fin 4) : next e i ≠ skip e i := by
  intro h
  have he := next_eq e i
  rw [h,skip_eq] at he
  exact (show i+2 ≠ i+1 by fin_cases i <;> decide) (e.injective he)
variable [NeZero m]
def cycleWall (ha : Positive a) (hp : 1 < p) (hr : ∀ i, 0 < r i) (k : Fin 5) (e : Order4)
    (hU : 0 < U) (hf : ∀ i, U ≤ forward e (flow a p k r) i) (i : Fin 4) : Walls (Set (Cell 3 m)) :=
  walls ha hp (hr (e i)).le k (e i) (distinct e i) hU (by
    rw [Grid.side,next_eq]; exact hf i)
def TestRows (m : ℕ) [NeZero m] (a : Table 5) (p : ℝ) (k : Fin 5) (r : Pt 4) (e : Order4) (U : ℝ) :=
  ∀ (ha : Positive a) (hp : 1 < p) (hr : ∀ i, 0 < r i) (hU : 0 < U)
    (hf : ∀ i, U ≤ forward e (flow a p k r) i) (i : Fin 4),
    RowTests (cycleWall (m := m) ha hp hr k e hU hf i) (gamma p) (r (e i)*selfScale a k (e i) p)
      (r (e i)*hat a p k (e i) (next e i))
end JointEntropy.Grid.PentWall
