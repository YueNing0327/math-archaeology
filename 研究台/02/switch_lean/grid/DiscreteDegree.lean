/- SPDX-License-Identifier: Apache-2.0
   A total-degree test by finite differences on an integer simplex. -/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace GridProbe
open Function

variable {E : Type*} [AddCommGroup E]

/-- Degree at most d in the finite-difference sense. -/
def Deg : ℕ → (E → ℚ) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ u : E, Deg n (fun x => f (x+u) - f x)

variable {f g : E → ℚ} {d : ℕ}

lemma Deg.const (d : ℕ) (v : ℚ) : Deg d (fun _ : E => v) := by
  induction d generalizing v with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih _

lemma Deg.add (a : Deg d f) (b : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (·+·) (a x y) (b x y)
  | succ d ih =>
    rw [Deg]
    intro u
    have e := ih (a u) (b u)
    convert e using 1
    funext x
    ring

lemma Deg.mul (a : Deg d f) (k : ℚ) : Deg d (fun x => k*f x) := by
  induction d generalizing f with
  | zero => exact fun x y => congrArg (k*·) (a x y)
  | succ d ih =>
    rw [Deg]
    intro u
    simpa only [mul_sub] using ih (a u)

lemma Deg.shift (a : Deg d f) (v : E) : Deg d (fun x => f (x+v)) := by
  induction d generalizing f with
  | zero => exact fun x y => a _ _
  | succ d ih =>
    rw [Deg]
    intro u
    simpa only [add_right_comm _ v u] using ih (a u)

lemma Deg.linear (a : Deg d f)
    (b : ∀ u : E, ∃ c : ℚ, ∀ x, g (x+u) = g x+c) :
    Deg (d+1) (fun x => g x * f x) := by
  induction d generalizing f with
  | zero =>
    rw [Deg]
    intro u
    obtain ⟨c,hc⟩ := b u
    rw [Deg]
    intro x y
    rw [hc,hc,a (x+u) x,a (y+u) x,a y x]
    ring
  | succ d ih =>
    rw [Deg]
    intro u
    obtain ⟨c,hc⟩ := b u
    have e := (ih (a u)).add ((a.shift u).mul c)
    convert e using 1
    funext x
    rw [hc]
    ring

lemma Deg.sum {ι : Type*} {g : ι → E → ℚ} (s : Finset ι) (a : ∀ i, Deg d (g i)) :
    Deg d (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.const (E:=E) d 0)
  | @insert i s hi ih => simpa [hi] using (a i).add ih

lemma Deg.refine (a : Deg d f) (u : E) (n : ℕ) (hn : 0 < n)
    (h : Periodic f (n • u)) : Periodic f u := by
  induction d generalizing f with
  | zero => exact fun x => a _ _
  | succ d ih =>
    let delta := fun x => f (x+u)-f x
    have hd : Periodic delta (n • u) := by
      intro x
      simp only [delta,add_right_comm x (n • u) u,h _]
    have step : Periodic delta u := ih (a u) hd
    intro x
    have calcN (j : ℕ) : f (x + j • u) - f x = (j:ℚ) * delta x := by
      induction j with
      | zero => simp
      | succ j ih' =>
        have c := step.nsmul j x
        change f (x+j • u+u)-f (x+j • u) = delta x at c
        rw [succ_nsmul,← add_assoc,Nat.cast_succ]
        linarith
    have e := calcN n
    rw [h x,sub_self] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left (show (n:ℚ) ≠ 0 by exact_mod_cast hn.ne')
    exact sub_eq_zero.mp z

lemma Deg.scale [Module ℚ E] (a : Deg d f) (u : E) (h : Periodic f u) (q : ℚ) :
    Periodic f (q • u) := by
  apply a.refine _ q.den q.den_pos
  rw [← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
  exact h.zsmul q.num

abbrev Vec (m : ℕ) := Fin m → ℚ
variable {m : ℕ}

def atom (i : Fin m) : Vec m := Pi.single i 1

def counts (v : List (Fin m)) : Vec m := (v.map atom).sum

/-- Vanishing on nonnegative integer points of total mass ≤ d forces global zero. -/
theorem on_simplex {F : Vec m → ℚ} (a : Deg d F)
    (vanish : ∀ v : List (Fin m), v.length ≤ d → F (counts v) = 0) :
    ∀ x, F x = 0 := by
  induction d generalizing F with
  | zero =>
    intro x
    rw [a x (counts [])]
    exact vanish [] (by simp)
  | succ d ih =>
    have per (i : Fin m) : Periodic F (atom i) := by
      have g : ∀ x, F (x+atom i)-F x=0 := by
        apply ih (a (atom i))
        intro v hv
        have p := vanish (i::v) (by simp [hv])
        rw [vanish v (by omega),sub_zero,add_comm]
        exact p
      exact fun x => sub_eq_zero.mp (g x)
    intro x
    have perSum (s : Finset (Fin m)) : Periodic F (∑ i ∈ s, x i • atom i) := by
      induction s using Finset.induction_on with
      | empty => simp [Periodic]
      | @insert i s hi ih' =>
        rw [Finset.sum_insert hi]
        exact (a.scale _ (per i) (x i)).add_period ih'
    have e : (∑ i, x i • atom i) = x := by
      ext i
      simp [Finset.sum_apply,atom,Pi.single_apply]
    have r := perSum Finset.univ
    rw [e] at r
    have h0 : F 0 = 0 := by simpa [counts] using vanish [] (by simp)
    simpa [h0] using r 0

end GridProbe
