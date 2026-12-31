/-
SPDX-License-Identifier: Apache-2.0
A split anchor: transfer only the designated cells of two rows.
Developed with OpenAI Codex.
-/
import Transport

open Finset PI8AProofPI8Reduction
open scoped Classical

namespace DeskLift
noncomputable section
variable {X : Type}

/-- Untouched cells lie on the lower face, chosen cells on the upper. -/
def tilt (flag : F X → Bool) (q : F X → ℝ) (g : F (Option X)) : ℝ :=
  if g none = flag (rest g) then q (rest g) else 0

def chosen (a b : F X) (j : X) (m : Y X) (h : F X) : Bool :=
  if (m = anchor a j ∧ h = a) ∨ (m = anchor b j ∧ h = b) then true else false

def blend (x y : ℝ) (a b : F X) (h : F X) : ℝ :=
  x * point a h + y * point b h

/-- Put x at a0, y at b0 and the complementary amounts y at a1, x at b1. -/
def balanced (w : Tab X) (a b : F X) (j : X) (x y : ℝ) : Tab (Option X) := fun t =>
  if t = fresh true then blend y x (ext true a) (ext true b)
  else if t = fresh false then blend x y (ext false a) (ext false b)
  else tilt (chosen a b j (pull t)) (w (pull t))

theorem balanced_old (w : Tab X) (a b : F X) (j : X) (x y : ℝ) (m : Y X) :
    balanced w a b j x y (old m) = tilt (chosen a b j m) (w m) := by simp [balanced]

theorem balanced_anchor (w : Tab X) (a b : F X) (j : X) (x y : ℝ) :
    balanced w a b j x y (anchor (ext true a) (some j)) (ext true a) = w (anchor a j) a ∧
    balanced w a b j x y (anchor (ext true b) (some j)) (ext true b) = w (anchor b j) b := by
  simp only [← old_anchor,balanced_old,tilt,ext_none,rest_ext,chosen]
  simp

theorem balanced_nonneg {w : Tab X} {a b : F X} {j : X} {x y : ℝ}
    (nn : ∀ m h, 0 ≤ w m h) (nx : 0 ≤ x) (ny : 0 ≤ y) :
    ∀ m h, 0 ≤ balanced w a b j x y m h := by
  intro m h
  have np (f : F (Option X)) : 0 ≤ point f h := by unfold point; split <;> norm_num
  unfold balanced
  split
  · exact add_nonneg (mul_nonneg ny (np _)) (mul_nonneg nx (np _))
  · split
    · exact add_nonneg (mul_nonneg nx (np _)) (mul_nonneg ny (np _))
    · unfold tilt; split <;> first | apply nn | exact le_rfl

variable [Fintype X]

theorem tilt_eval (q : F X → ℝ) (flag : F X → Bool)
    (p : F (Option X) → Prop) [DecidablePred p] :
    (∑ g, if p g then tilt flag q g else 0) =
      ∑ h, if p (ext (flag h) h) then q h else 0 := by
  rw [← cube.sum_comp (fun g => if p g then tilt flag q g else 0),
      Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  have ce (d : Bool) (u : F X) : cube (d,u) = ext d u := rfl
  refine sum_congr rfl ?_
  intro h _
  cases he : flag h <;> simp [ce,tilt,he]

theorem tilt_mass (q : F X → ℝ) (flag : F X → Bool) (s : Y (Option X)) :
    mass (tilt flag q) s = ∑ h, if fits s (ext (flag h) h) then q h else 0 := by
  refine Eq.trans ?_ (tilt_eval q flag (fits s))
  unfold mass
  refine sum_congr (congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)) ?_
  intro g _
  split_ifs <;> rfl

def reward (s : Y X) (v : F X) (z : ℝ) : ℝ := if fits s v then z else 0

theorem reward_nonneg (s : Y X) (v : F X) {z : ℝ} (nz : 0 ≤ z) : 0 ≤ reward s v z := by
  unfold reward; split <;> first | exact nz | exact le_rfl

theorem blend_eval (x y : ℝ) (a b : F X) (p : F X → Prop) [DecidablePred p] :
    (∑ g, if p g then blend x y a b g else 0) =
    (if p a then x else 0) + (if p b then y else 0) := by
  have e (g : F X) :
      (if p g then blend x y a b g else 0) =
      (if g = a then (if p a then x else 0) else 0) +
      (if g = b then (if p b then y else 0) else 0) := by
    by_cases ha : g = a <;> by_cases hb : g = b <;> simp_all [blend,point]
    split <;> simp_all
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_eq',sum_ite_eq']
  simp

theorem blend_mass (x y : ℝ) (a b : F X) (s : Y X) :
    mass (blend x y a b) s = reward s a x + reward s b y :=
  blend_eval x y a b (fits s)

theorem balanced_total {w : Tab X} {a b : F X} {j : X} {x y : ℝ}
    (hw : ∀ m, ∑ h, w m h = 1) (total : x + y = 1) :
    ∀ t, ∑ h, balanced w a b j x y t h = 1 := by
  intro t
  by_cases u : t = fresh true
  · simp only [balanced,ite_eq_left u]
    have h := blend_eval y x (ext true a) (ext true b) (fun _ => True)
    simp [add_comm y x,total] at h
    refine Eq.trans ?_ h
    exact sum_congr (congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  by_cases v : t = fresh false
  · simp only [balanced,ite_eq_right u,ite_eq_left v]
    have h := blend_eval x y (ext false a) (ext false b) (fun _ => True)
    simp [total] at h
    refine Eq.trans ?_ h
    exact sum_congr (congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  simp only [balanced,ite_eq_right u,ite_eq_right v]
  simpa [hw] using tilt_eval (w (pull t)) (chosen a b j (pull t)) (fun _ => True)

omit [Fintype X] in
theorem forced_true {H : Set (F X)} {a b : F X} {j : X} {s : Y (Option X)}
    (agree : ∀ i, i ≠ j → a i = b i)
    (r : realS (expand H a b) s) (one : (none,true) ∈ s) :
    (fits s (ext true a) ∧ fits s (ext true b)) ∨
    (old (anchor a j) ⊆ s ∧ fits s (ext true a)) ∨
    (old (anchor b j) ⊆ s ∧ fits s (ext true b)) := by
  rcases upper agree r one with f|aonly
  · have swap : expand H b a = expand H a b := Set.insert_comm _ _ _
    rcases upper (a:=b) (b:=a) (j:=j) (fun i hi => (agree i hi).symm)
      (show realS (expand H b a) s by rwa [swap]) one with g|bonly
    · exact Or.inl ⟨g,f⟩
    · exact Or.inr (Or.inr bonly)
  · exact Or.inr (Or.inl aonly)

end
end DeskLift
