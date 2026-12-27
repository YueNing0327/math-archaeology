import JointEntropy.PentProjectionTransfer
import JointEntropy.FiveTransfer

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Five

def primary (A : Set (Cell 4 m)) (i : Fin 4) : Fin 4 → ℝ :=
  i.insertNth 0 (fun l => position (foot A i) l)
def secondary (A : Set (Cell 4 m)) (i : Fin 4) : Fin 4 → ℝ :=
  i.insertNth 0 (fun l => position (badBase (tracks A i)) l)
def charge (p : ℝ) (A : Set (Cell 4 m)) (i : Fin 4) : Fin 4 → ℝ :=
  i.insertNth 0 (angular p A i)
def M (A : Set (Cell 4 m)) (e : Order4) (i : Fin 4) := primary A (e i) (e (i+1))
def C (A : Set (Cell 4 m)) (e : Order4) (i : Fin 4) := secondary A (e i) (e (i+1))
def X (p : ℝ) (A : Set (Cell 4 m)) (e : Order4) (i : Fin 4) := charge p A (e (i-1)) (e i)

theorem primary_side (A : Set (Cell 4 m)) (i : Fin 4) (l : Fin 3) :
    primary A i (i.succAbove l) = position (foot A i) l := Fin.insertNth_apply_succAbove ..
theorem secondary_side (A : Set (Cell 4 m)) (i : Fin 4) (l : Fin 3) :
    secondary A i (i.succAbove l) = position (badBase (tracks A i)) l := Fin.insertNth_apply_succAbove ..
theorem charge_side (p : ℝ) (A : Set (Cell 4 m)) (i : Fin 4) (l : Fin 3) :
    charge p A i (i.succAbove l) = angular p A i l := Fin.insertNth_apply_succAbove ..

theorem charge_nonneg (hp : 1 < p) (A : Set (Cell 4 m)) (i j : Fin 4) :
    0 ≤ charge p A i j := by
  by_cases h : j = i
  · simp [h,charge]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  rw [charge_side]
  exact angular_nonneg hp _ _ _

theorem jump_triangle [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell 4 m))
    (e : Order4) (i : Fin 4) :
    3*V A + 1.032*(charge p A (e i) (e (i+2)) + X p A e (i+3) + X p A e i) ≤
      primary A (e i) (e (i+2)) + secondary A (e i) (e (i+2)) +
      (M A e (i+2) + C A e (i+2)) + (M A e (i+3) + C A e (i+3)) := by
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (e.injective.ne (show i+2 ≠ i by fin_cases i <;> decide))
  obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (e.injective.ne (show i+3 ≠ i+2 by fin_cases i <;> decide))
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq (e.injective.ne (show i ≠ i+3 by fin_cases i <;> decide))
  have eq (a b : Fin 4) (t : Fin 3) (h : a.succAbove t = b) :
      charge p A a b = angular p A a t ∧ primary A a b + secondary A a b = PentTriangle.wall A a t := by
    subst b; rw [charge_side,primary_side,secondary_side]; exact ⟨rfl,rfl⟩
  simp only [X,M,C,show i+3-1 = i+2 by fin_cases i <;> decide,
    show i-1 = i+3 by fin_cases i <;> decide,show i+2+1 = i+3 by rw [add_assoc]; rfl,
    show i+3+1 = i by fin_cases i <;> decide,(eq _ _ _ hl).1,(eq _ _ _ hl).2,
    (eq _ _ _ hr).1,(eq _ _ _ hr).2,(eq _ _ _ hs).1,(eq _ _ _ hs).2]
  exact cyclic hp A hl hr hs

end JointEntropy.Grid.PentProjection
