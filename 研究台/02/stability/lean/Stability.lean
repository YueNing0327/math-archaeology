/-
SPDX-License-Identifier: Apache-2.0
Perturbative compression of noncommuting products. No division by the step bound.
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace DeskStability
noncomputable section

variable {A : Type*} [NormedRing A] {P : A}

def late (P : A) (w : List A) : A := P * w.prod * P
def early (P : A) (w : List A) : A := (w.map fun x => P * x * P).prod * P
def leak (P : A) (w : List A) : A := (1-P) * w.prod * P
def err (P : A) (w : List A) : A := late P w - early P w

private theorem comp (hp : P * P = P) : (1-P)*(1-P) = 1-P := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]

private theorem sandwich (hh : ‖P‖ ≤ 1) {x : A} {r : ℝ} (hx : ‖x‖ ≤ r) :
    ‖P * x * P‖ ≤ r := by
  calc
    _ ≤ ‖P*x‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ ‖P*x‖ * 1 := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = ‖P*x‖ := mul_one _
    _ ≤ ‖P‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ r := by simpa using hx

private theorem split (hp : P*P=P) (x y z : A) :
    x*y*z = x*y*P*(P*z) + x*y*(1-P)*((1-P)*z) := by
  rw [← mul_assoc (x*y*P),mul_assoc (x*y) P P,hp,
      ← mul_assoc (x*y*(1-P)),mul_assoc (x*y) (1-P) (1-P),comp hp,
      ← add_mul,← mul_add,add_sub_cancel,mul_one]

theorem leak_step (hp : P*P=P) (x : A) (w : List A) :
    leak P (x::w) = (1-P)*x*P * late P w + (1-P)*x*(1-P) * leak P w := by
  unfold leak late
  rw [List.prod_cons,mul_assoc (1-P),mul_assoc (1-P) w.prod,mul_assoc P w.prod]
  simpa only [mul_assoc] using split hp (1-P) x (w.prod*P)

theorem err_step (hp : P*P=P) (x : A) (w : List A) :
    err P (x::w) = P*x*P * err P w + P*x*(1-P) * leak P w := by
  have hl : late P (x::w) = P*x*P * late P w + P*x*(1-P) * leak P w := by
    unfold late leak
    rw [List.prod_cons]
    simpa only [mul_assoc] using split hp P x (w.prod*P)
  unfold err
  rw [hl, mul_sub (P*x*P) (late P w), sub_add_eq_add_sub]
  simp only [early, List.map_cons, List.prod_cons, mul_assoc]

def fee (ρ d e : ℝ) (n : ℕ) := (n.choose 2 : ℝ) * ρ^(n-2) * d * e
def loss (ρ e : ℝ) (n : ℕ) := (n : ℝ) * ρ^(n-1) * e

private theorem loss_step (ρ e : ℝ) (n : ℕ) :
    e * ρ^n + ρ * loss ρ e n = loss ρ e (n+1) := by
  cases n with
  | zero => simp [loss]
  | succ n =>
    simp only [loss, Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    ring

private theorem fee_step (ρ d e : ℝ) (n : ℕ) :
    ρ * fee ρ d e n + d * loss ρ e n = fee ρ d e (n+1) := by
  match n with
  | 0 => simp [fee,loss,Nat.choose]
  | 1 => simp [fee,loss,Nat.choose]
  | n+2 =>
    have h : Nat.choose (n+2+1) 2 = n+2 + Nat.choose (n+2) 2 := by
      rw [Nat.choose_succ_left (n+2) 2 (by decide),Nat.choose_one_right]
    have a : n+2-1=n+1 := rfl
    have b : n+2+1-2=n+1 := rfl
    simp only [fee,loss,h,a,b,Nat.add_sub_cancel,Nat.cast_add,pow_succ]
    ring

/-- The two off-diagonal leaks may have different sizes. P need not be self-adjoint. -/
theorem estimates (hp : P*P=P) (hP : ‖P‖ ≤ 1) (hQ : ‖1-P‖ ≤ 1)
    {ρ d e : ℝ} (hr : 0 ≤ ρ) (hd : 0 ≤ d) (he : 0 ≤ e) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ ‖P*x*(1-P)‖ ≤ d ∧ ‖(1-P)*x*P‖ ≤ e) :
    ‖w.prod * P‖ ≤ ρ ^ w.length ∧
    ‖leak P w‖ ≤ loss ρ e w.length ∧
    ‖err P w‖ ≤ fee ρ d e w.length := by
  induction w with
  | nil =>
    simp [leak,err,early,late,loss,fee,hp,hP,sub_mul]
  | cons x w ih =>
    obtain ⟨hx,hD,hE⟩ := h x (by simp)
    obtain ⟨hi,hL,hF⟩ := ih (fun y hy => h y (by simp [hy]))
    have hlow : ‖late P w‖ ≤ ρ ^ w.length := by
      rw [late,mul_assoc]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans
        (by simpa using hi))
    rw [List.length_cons]
    refine ⟨?_,?_,?_⟩
    · rw [List.prod_cons,mul_assoc,pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul hx hi (norm_nonneg _) hr)
    · rw [leak_step hp, ← loss_step]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul hE hlow (norm_nonneg _) he))
        ((norm_mul_le _ _).trans (mul_le_mul (sandwich hQ hx) hL (norm_nonneg _) hr)))
    · rw [err_step hp, ← fee_step]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (sandwich hP hx) hF (norm_nonneg _) hr))
        ((norm_mul_le _ _).trans (mul_le_mul hD hL (norm_nonneg _) hd)))

theorem two_leaks (hp : P*P=P) (hP : ‖P‖ ≤ 1) (hQ : ‖1-P‖ ≤ 1)
    {ρ d e : ℝ} (hr : 0 ≤ ρ) (hd : 0 ≤ d) (he : 0 ≤ e) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ ‖P*x*(1-P)‖ ≤ d ∧ ‖(1-P)*x*P‖ ≤ e) :
    ‖late P w - early P w‖ ≤ (w.length.choose 2 : ℝ) * ρ^(w.length-2) * d * e :=
  (estimates hp hP hQ hr hd he w h).2.2

theorem equal_leaks (hp : P*P=P) (hP : ‖P‖ ≤ 1) (hQ : ‖1-P‖ ≤ 1)
    {ρ δ : ℝ} (hr : 0 ≤ ρ) (hd : 0 ≤ δ) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ ‖P*x*(1-P)‖ ≤ δ ∧ ‖(1-P)*x*P‖ ≤ δ) :
    ‖late P w - early P w‖ ≤ (w.length.choose 2 : ℝ) * ρ^(w.length-2) * δ^2 := by
  rw [sq,← mul_assoc]
  exact two_leaks hp hP hQ hr hd hd w h

end
end DeskStability
